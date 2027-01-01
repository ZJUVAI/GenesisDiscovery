# Track A Stage 7.2 Multi-Phase Sharp Parametric Inequality Discoveries

Report date: `2027-01-01`.
Scope: Stage 7.2 Track A multi-phase ($K = 3$ and $K = 4$) sharp parametric inequalities in 3 and 4 variables, pure-L0 certification through `PartitionCert::ExhaustiveChainSplit`, exact 128-bit counterexamples, and negative mutation testing.
Source binary: [sharp_stage7.rs](../crates/discover/src/bin/sharp_stage7.rs) (zero references to benchmark paths, zero `.unwrap()` or `.expect()` calls, maximum 32 worker threads).
Trusted verifier: [sharp_param.rs](../crates/verify/src/sharp_param.rs) (`verify::sharp_param::verify_partitioned_piecewise_sharp`, 100% pure Rust, zero C dependencies, zero floating-point accept or reject decisions).

This report states verified facts, numerical screening results, and unknown prior-art status separately.
Every evidence level is strict and unmerged (`proved`, `disproved`, `numeric`, `known`, `checked`, `unknown`).
No novelty claim is made in this report.
Section 6 records the 47-query `Gemini Helium (High)` prior-art audit and its conservative verdicts.

---

## 1. Executive Summary

The binary [sharp_stage7.rs](../crates/discover/src/bin/sharp_stage7.rs) runs leak-free float64 grid scans (`numeric`), constructs pure-L0 DAG certificates (`ProofCert`), replays all six multi-phase theorems through `verify_partitioned_piecewise_sharp` with `PartitionCert::ExhaustiveChainSplit` (`proved`), disproves tightened bounds and cross-threshold regime extensions via exact 128-bit `verify::verify_counterexample` (`disproved`), proves strict sub-optimality at $C^1$-smooth second-order bifurcations (`proved`), and runs a negative mutation battery covering bound perturbations and chain-split structure.

**Measured verification results (`cargo run --release --offline -p discover --bin sharp_stage7`, 32 threads, `PolyLimits::default()`):**

| Family | Theorem ID | Vars | Regimes ($K$) | Phase and Ordered Thresholds | Competing Extremal Geometries | Sharpness Kinds | Evidence | Ordering Steps | Regime Steps | Total L0 Steps | Replay Time | Prior-Art Status |
|---|---|---:|---:|---|---|---|---|---:|---|---:|---:|---|
| **7A** | **7A1** (4-var cyclic rational) | 4 | 3 | $b$ across $1 < 2 a - 1$ ($a > 1$) | Adjacent pair $(1,1,0,0)$ / Center $(1,1,1,1)$ / Alternating $(1,0,1,0)$ | `Bdry`, `Att`, `Bdry` | `proved` | 4 | `[127, 108, 132]` | 371 | 182.2 ms | `known method, exact-form priority unresolved` (§6) |
| **7A** | **7A2** (4-var cyclic radical-denom) | 4 | 3 | $b$ across $3 - a < a - 1$ ($2 < a < 3$) | Single spike $(1,0,0,0)$ / Center $(1,1,1,1)$ / Alternating $(1,0,1,0)$ | `Bdry`, `Att`, `Bdry` | `proved` | 4 | `[197, 160, 172]` | 533 | 114.4 ms | `known method, exact-form priority unresolved` (§6) |
| **7B** | **7B1** (3-var cyclic radical-denom) | 3 | 3 | $a$ across $1 < 1 + 2 b$ ($0 < b < 2, 2 a > b$) | Vertex $(1,0,0)$ / Edge $(1,1,0)$ / Center $(1,1,1)$ | `Bdry`, `Bdry`, `Att` | `proved` | 4 | `[131, 160, 116]` | 411 | 55.5 ms | `known method, exact-form priority unresolved` (§6) |
| **7B** | **7B2** (3-var symmetric rational) | 3 | 3 | $c$ across $1 < 5$ ($c > 0$) | Vertex $(1,0,0)$ / Edge $(1/2,1/2,0)$ / Center $(1/3,1/3,1/3)$ | `Att`, `Att`, `Att` | `proved` | 2 | `[100, 3334, 2633]` | 6,069 | 128.4 ms | `known method, exact-form priority unresolved` (§6) |
| **7C** | **7C1** (3-var shifted quartic) | 3 | 4 | $36 a$ across $19 - 22 b - 5 b^2 < 54 - 18 b^2 < 36 b + 72$ ($-1 < b < 1/5$) | Center $(1/3,1/3,1/3)$ / Edge $(1/2,1/2,0)$ / Asymmetric radical edge / Vertex $(1,0,0)$ | `Att`, `Att`, `Att`, `Att` | `proved` | 15 | `[66, 85, 78, 46]` | 290 | 27.5 ms | `known method, exact-form priority unresolved` (§6) |
| **7C** | **7C2** (4-var four-stratum simplex) | 4 | 4 | $192 a$ across $112 - 9 b < 160 < 288$ ($b > 0$) | 4-equal $(1/4)^4$ / 3-equal $(1/3)^3,0$ / 2-equal $(1/2)^2,0^2$ / 1-spike $(1,0,0,0)$ | `Att`, `Att`, `Att`, `Att` | `proved` | 8 | `[95, 158, 108, 49]` | 418 | 22.5 ms | `known method, exact-form priority unresolved` (§6) |

**Measured totals:**
- Distinct multi-phase theorems verified (`proved`, `PiecewiseCoverage::ExhaustiveChainSplit`): **6** (**4** with $K = 3$, **2** with $K = 4$; **3** in 3 variables, **3** in 4 variables; **20** certified regimes total).
- Theorems with symbolic parameter-dependent thresholds: **5 / 6** (`7A1`, `7A2`, `7B1`, `7C1`, `7C2`), including **3** symbolic thresholds and a nonlinear quadratic `SquareNonNeg(b + 1)` ordering proof in `7C1`.
- Total pure-L0 kernel steps replayed across all 6 chain theorems: **8,092** (plus **18** pure-L0 steps for the 2 `7C1` $C^1$-bifurcation strict sub-optimality proofs = **8,110** total L0 steps; **0** false proofs).
- Exact 128-bit counterexamples verified (`disproved` via `verify::verify_counterexample`): **46 / 46** (**20** tightened per-regime bounds + **26** cross-threshold regime extensions).
- Negative mutations tested and rejected: **55 / 55** (**40** per-regime loosened/tightened bound mutations + **15** `ExhaustiveChainSplit` structural mutations; **0** accepted).
- End-to-end wall time: **2.66 s**.

---

## 2. Family 7A — 4-Variable Cyclic Multi-Phase Rational and Radical Envelopes ($K = 3$)

In this section, $\sum_{\text{cyc}}$ denotes the cyclic sum over the four cyclic shifts of $(x, y, z, w)$.
Parameters appear nonlinearly inside all four denominators.

**Numerical discovery scan (`numeric` evidence only):**
- `7A1` tested 32 parameter pairs $(a, b)$ over 619 positive state points (including structured boundary rays). Every sampled pair matched the three-regime theoretical infimum (minimum margin $-2.220 \times 10^{-16}$).
- `7A2` tested 24 parameter pairs $(a, b)$ over 619 positive state points. Every sampled pair matched the three-regime theoretical infimum (minimum margin $-2.220 \times 10^{-16}$).

### 2.1 Theorem 7A1 — 4-Variable Cyclic Symmetric-Neighbor Rational Envelope (`proved`)

Global parameter domain: $a > 1$, $b > 0$.
State domain: $x > 0$, $y > 0$, $z > 0$, $w > 0$.
Objective:

$$G_{a, b}(x, y, z, w) = \frac{x}{x + a(y + w) + b z} + \frac{y}{y + a(z + x) + b w} + \frac{z}{z + a(w + y) + b x} + \frac{w}{w + a(x + z) + b y}.$$

Exhaustive chain partition (`ExhaustiveChainSplit`): `phase_expr = b`, `thresholds = [1, 2*a - 1]`.
The L0 `ordering_certs[0]` proves $1 \le 2 a - 1$ from $a > 1$ via $2(a - 1) > 0$ (4 L0 steps).

1. **Regime 1 ($0 < b \le 1$):**
   $$G_{a, b}(x, y, z, w) \ge \frac{2}{1 + a}.$$
   Sharpness: `BoundaryLimit` along the **adjacent pair** curve $(1, 1, t, t)$ for $0 < t \le 1$ ($q = 1$, $K = 2$; 127 L0 steps).
2. **Regime 2 ($1 \le b \le 2 a - 1$):**
   $$G_{a, b}(x, y, z, w) \ge \frac{4}{1 + 2 a + b}.$$
   Sharpness: `Attained` at the **symmetric center** $(1, 1, 1, 1)$ (108 L0 steps).
3. **Regime 3 ($b \ge 2 a - 1$):**
   $$G_{a, b}(x, y, z, w) \ge \frac{2}{1 + b}.$$
   Sharpness: `BoundaryLimit` along the **alternating diagonal** curve $(1, t, 1, t)$ for $0 < t \le 1$ ($q = 1$, $K = 1$; 132 L0 steps).

**Pure-L0 proof structure:**
Let $p = x + z$, $q = y + w$, and $Q = \sum_{\text{cyc}} x d_1 = p^2 + q^2 + 2 a p q + 2(b - 1)(x z + y w) > 0$.
Multiplying the cleared numerator by $Q > 0$ splits off the six-pair Cauchy–Schwarz sum of squares $\sum_{i < j} x_i x_j d_k d_l (d_i - d_j)^2 \ge 0$ plus $d_1 d_2 d_3 d_4$ times a regime-specific nonnegative form:
- Regime 1: $(1 + a)(p + q)^2 - 2 Q = (a - 1)(p - q)^2 + 4(1 - b)(x z + y w) \ge 0$.
- Regime 2: $(1 + 2 a + b)(p + q)^2 - 4 Q = (2 a - 1 - b)(p - q)^2 + 2(b - 1)\big((x - z)^2 + (y - w)^2\big) \ge 0$.
- Regime 3: $(1 + b)(p + q)^2 - 2 Q = (b - 1)\big((x - z)^2 + (y - w)^2\big) + 2(b + 1 - 2 a) p q \ge 0$.
`DivPosFactor` by $Q > 0$ closes each regime without case splits. Total replay: **371 L0 steps**, **182.2 ms**.

### 2.2 Theorem 7A2 — 4-Variable Cyclic Radical-Denominator Envelope (`proved`)

Global parameter domain: $2 < a < 3$, $b > 0$.
State domain: $x > 0$, $y > 0$, $z > 0$, $w > 0$.
Objective:

$$P_{a, b}(x, y, z, w) = \frac{x}{x + a\sqrt{y}\sqrt{w} + b z} + \frac{y}{y + a\sqrt{z}\sqrt{x} + b w} + \frac{z}{z + a\sqrt{w}\sqrt{y} + b x} + \frac{w}{w + a\sqrt{x}\sqrt{z} + b y}.$$

Exhaustive chain partition (`ExhaustiveChainSplit`): `phase_expr = b`, with **two symbolic parameter-dependent thresholds** `thresholds = [3 - a, a - 1]`.
The L0 `ordering_certs[0]` proves $3 - a \le a - 1$ from $a > 2$ via $2(a - 2) > 0$ (4 L0 steps).

1. **Regime 1 ($0 < b \le 3 - a$):**
   $$P_{a, b}(x, y, z, w) \ge 1.$$
   Sharpness: `BoundaryLimit` along the **single-spike** curve $(1, t^2, t^2, t^2)$ for $0 < t \le 1$ ($q = 1$, $K(b) = \frac{b + 1}{b}$; 197 L0 steps).
2. **Regime 2 ($3 - a \le b \le a - 1$):**
   $$P_{a, b}(x, y, z, w) \ge \frac{4}{1 + a + b}.$$
   Sharpness: `Attained` at the **symmetric center** $(1, 1, 1, 1)$ (160 L0 steps).
3. **Regime 3 ($b \ge a - 1$):**
   $$P_{a, b}(x, y, z, w) \ge \frac{2}{1 + b}.$$
   Sharpness: `BoundaryLimit` along the **alternating diagonal** curve $(1, t^2, 1, t^2)$ for $0 < t \le 1$ (quadratic squeeze $q = 2$, $K = 1$; 172 L0 steps).

**Pure-L0 proof structure:**
Each regime lifts $u = \sqrt{x}, v = \sqrt{y}, r = \sqrt{z}, s = \sqrt{w}$ via four degree-2 `RadicalLift` steps.
Setting $X = (u - r)^2$, $Y = (v - s)^2$, $A = u r$, $B = v s$, and $Q = \sum_{\text{cyc}} x d_1 > 0$:
- Regime 1 uses $(x + y + z + w)^2 - Q = 2 X Y + (4 - a)(X B + Y A) + 2(1 - b)(A - B)^2 + 4(3 - a - b) A B \ge 0$ modulo the four lift equations.
- Regime 2 writes $2(a - 2)\big((1 + a + b)(x + y + z + w)^2 - 4 Q\big)$ as an exact nonnegative convex combination of the $b = 3 - a$ and $b = a - 1$ SOS forms, then applies `DivPosFactor` by $2(a - 2) > 0$.
- Regime 3 uses $(1 + b)(x + y + z + w)^2 - 2 Q = (b - 1)\big((x - z)^2 + (y - w)^2\big) + a\big((x + z)(v - s)^2 + (y + w)(u - r)^2\big) + 2(b + 1 - a)(x + z)(y + w) \ge 0$.
Total replay: **533 L0 steps**, **114.4 ms**.

---

## 3. Family 7B — 3-Variable Multi-Phase Radical and Rational Envelopes ($K = 3$)

In this section, $\sum_{\text{cyc}}$ denotes the cyclic sum over the three cyclic shifts of $(x, y, z)$.

**Numerical discovery scan (`numeric` evidence only):**
- `7B1` tested 32 parameter pairs $(a, b)$ over 359 positive state points (minimum margin $-5.551 \times 10^{-17}$).
- `7B2` tested 9 parameter values $c \in [0.2, 25]$ over 312 simplex points (minimum margin $-2.220 \times 10^{-16}$).

### 3.1 Theorem 7B1 — 3-Variable Cyclic Negative-Cross-Radical Envelope (`proved`)

Global parameter domain: $0 < b < 2$, $2 a > b$.
State domain: $x > 0$, $y > 0$, $z > 0$.
Objective:

$$N_{a, b}(x, y, z) = \frac{x}{x + a(y + z) - b\sqrt{y}\sqrt{z}} + \frac{y}{y + a(z + x) - b\sqrt{z}\sqrt{x}} + \frac{z}{z + a(x + y) - b\sqrt{x}\sqrt{y}}.$$

Exhaustive chain partition (`ExhaustiveChainSplit`): `phase_expr = a`, `thresholds = [1, 1 + 2*b]`.
The L0 `ordering_certs[0]` proves $1 \le 1 + 2 b$ from $b > 0$ via $2 b > 0$ (4 L0 steps).

1. **Regime 1 ($b/2 < a \le 1$):**
   $$N_{a, b}(x, y, z) \ge 1.$$
   Sharpness: `BoundaryLimit` along the **vertex** curve $(1, t^2, t^2)$ for $0 < t \le 1$ ($q = 1$, $K(a, b) = \frac{2}{2 a - b}$; 131 L0 steps).
2. **Regime 2 ($1 \le a \le 1 + 2 b$):**
   $$N_{a, b}(x, y, z) \ge \frac{2}{1 + a}.$$
   Sharpness: `BoundaryLimit` along the **2-equal edge** curve $(1, 1, t^2)$ for $0 < t \le 1$ ($q = 1$, $K(a, b) = \frac{4 a - 2 b + 1}{2 a - b}$; 160 L0 steps).
3. **Regime 3 ($a \ge 1 + 2 b$):**
   $$N_{a, b}(x, y, z) \ge \frac{3}{1 + 2 a - b}.$$
   Sharpness: `Attained` at the **symmetric center** $(1, 1, 1)$ (116 L0 steps).

**Pure-L0 proof structure:**
Lifts $u = \sqrt{x}, v = \sqrt{y}, w = \sqrt{z}$ (`RadicalLift`, degree 2) and certifies denominator positivity via $x + a(y + z) - b v w = x + a(v - w)^2 + (2 a - b) v w > 0$.
Uses the zero-case-split degree-4 Schur-product identity:

$$K(u, v, w) = (u^2 + v^2 + w^2)^2 - 4(u^2 v^2 + v^2 w^2 + w^2 u^2) + u v w (u + v + w) = \frac{1}{2}\sum_{\text{cyc}}(u - v)^2(u + v - w)^2 + \sum_{\text{cyc}} u v (u - v)^2 \ge 0.$$

With $Q = \sum_{\text{cyc}} x d_1 > 0$:
- Regime 1: $(x + y + z)^2 - Q = 2(1 - a)(x y + y z + z x) + b u v w (u + v + w) \ge 0$.
- Regime 2: $(1 + a)(x + y + z)^2 - 2 Q = (a - 1) K + (1 + 2 b - a) u v w (u + v + w) \ge 0$.
- Regime 3: $(1 + 2 a - b)(x + y + z)^2 - 3 Q = (a - 1 - 2 b)\sum_{\text{cyc}}(x - y)^2 + 3 b K \ge 0$.
Total replay: **411 L0 steps**, **55.5 ms**.

### 3.2 Theorem 7B2 — 3-Variable Symmetric Quadratic-Denominator Rational Envelope (`proved`)

Global parameter domain: $c > 0$.
State domain: $x \ge 0$, $y \ge 0$, $z \ge 0$, $x + y + z = 1$.
Objective:

$$L_c(x, y, z) = \frac{(y + z)^2}{c x^2 + (y + z)^2} + \frac{(z + x)^2}{c y^2 + (z + x)^2} + \frac{(x + y)^2}{c z^2 + (x + y)^2}.$$

Equivalently, setting $a = 1/c > 0$ gives the upper bound $\sum_{\text{cyc}} \frac{x^2}{x^2 + a(y + z)^2} \le \max\!\left(1,\; \frac{2}{1 + a},\; \frac{3}{1 + 4 a}\right)$.
Naive Cauchy–Schwarz fails on Regimes 2 and 3 because $(2 p_1)^2 / \sum(c x^2 + (y + z)^2) < 12 / (c + 4)$ off $(1/3, 1/3, 1/3)$, and single-term tangent lines at $1/3$ fail for $5 \le c < 8$.

Exhaustive chain partition (`ExhaustiveChainSplit`): `phase_expr = c`, `thresholds = [1, 5]`.
The L0 `ordering_certs[0]` proves $1 \le 5$ (2 L0 steps).

1. **Regime 1 ($0 < c \le 1$):**
   $$L_c(x, y, z) \ge 2, \qquad \text{Attained at vertex } (1, 0, 0) \text{ (100 L0 steps)}.$$
2. **Regime 2 ($1 \le c \le 5$):**
   $$L_c(x, y, z) \ge \frac{3 + c}{1 + c}, \qquad \text{Attained at 2-equal edge } \left(\frac{1}{2}, \frac{1}{2}, 0\right) \text{ (3,334 L0 steps)}.$$
3. **Regime 3 ($c \ge 5$):**
   $$L_c(x, y, z) \ge \frac{12}{c + 4}, \qquad \text{Attained at symmetric center } \left(\frac{1}{3}, \frac{1}{3}, \frac{1}{3}\right) \text{ (2,633 L0 steps)}.$$

**Pure-L0 proof structure:**
All three denominators are proved strictly positive on the closed simplex via $(1 + c)(c x^2 + (y + z)^2) = c + (c x - y - z)^2 > 0$ and `DivPosFactor`.
- Regime 1 decomposes $L_c - 2 = (L_c - L_1) + (L_1 - 2)$ with zero case splits, using $L_1 - 2 = \frac{2 x y z\big(x^3 + y^3 + z^3 + 3\sum x^2(y + z) + 4 x y z\big)}{\prod_{\text{cyc}}(x^2 + (y + z)^2)} \ge 0$.
- Regimes 2 and 3 use a 6-leaf $S_3$ ordering `CaseSplitCert` (`hi >= mid >= lo >= 0`, $u = \text{mid} - \text{lo} \ge 0$, $v = \text{hi} - \text{mid} \ge 0$).
  - On Regime 2, expanding $64 \cdot \text{Num}(L_c - \frac{3 + c}{1 + c})$ in the Bernstein basis $p = 5 - c \ge 0$, $q = c - 1 \ge 0$ yields 26 nonnegative $(lo, u, v)$ monomial groups with 121 strictly positive integer coefficients.
  - On Regime 3, expanding $\text{Num}(L_c - \frac{12}{c + 4})$ in $d = c - 5 \ge 0$ yields 25 nonnegative $(lo, u, v)$ monomial groups with 95 strictly positive integer coefficients.
Total replay: **6,069 L0 steps**, **128.4 ms**.

---

## 4. Family 7C — Four-Phase ($K = 4$) Simplex Envelopes in 3 and 4 Variables

**Numerical discovery scan (`numeric` evidence only):**
- `7C1` tested 40 parameter pairs $(a, b)$ over 312 3-simplex points (minimum margin $-6.939 \times 10^{-18}$).
- `7C2` tested 28 parameter pairs $(a, b)$ over 347 4-simplex points (minimum margin $-1.110 \times 10^{-16}$).

### 4.1 Theorem 7C1 — 3-Variable Shifted-Quartic $K = 4$ Envelope with Three Symbolic Thresholds (`proved`)

Global parameter domain: $b > -1$, $5 b < 1$ (and $a \in \mathbb{R}$ unconstrained).
State domain: $x \ge 0$, $y \ge 0$, $z \ge 0$, $x + y + z = 1$.
Objective:

$$J_{a, b}(x, y, z) = x^2\big(x - b(y + z)\big)^2 + y^2\big(y - b(z + x)\big)^2 + z^2\big(z - b(x + y)\big)^2 - a(x^2 + y^2 + z^2).$$

Exhaustive chain partition (`ExhaustiveChainSplit`): `phase_expr = 36*a`, with **all three thresholds symbolic in $b$**:

$$\tau_1(b) = 19 - 22 b - 5 b^2, \qquad \tau_2(b) = 54 - 18 b^2, \qquad \tau_3(b) = 36 b + 72.$$

**Non-trivial pure-L0 threshold ordering proofs (`ordering_certs`, 15 L0 steps total):**
- `ordering_certs[0]` proves $\tau_1(b) \le \tau_2(b)$ via $\tau_2(b) - \tau_1(b) = (b + 1)(35 - 13 b) > 0$, deriving $35 - 13 b = \frac{162 + 13(1 - 5 b)}{5} > 0$ from $1 - 5 b > 0$.
- `ordering_certs[1]` proves $\tau_2(b) \le \tau_3(b)$ via the nonlinear quadratic square $\tau_3(b) - \tau_2(b) = 18(b + 1)^2 \ge 0$ (`SquareNonNeg(b + 1)`).

The four competing regimes are:

1. **Regime 1 ($36 a \le 19 - 22 b - 5 b^2$):**
   $$J_{a, b}(x, y, z) \ge \frac{(1 - 2 b)^2 - 9 a}{27}, \qquad \text{Attained at symmetric center } \left(\frac{1}{3}, \frac{1}{3}, \frac{1}{3}\right) \text{ (66 L0 steps)}.$$
2. **Regime 2 ($19 - 22 b - 5 b^2 \le 36 a \le 54 - 18 b^2$):**
   $$J_{a, b}(x, y, z) \ge \frac{(1 - b)^2 - 4 a}{8}, \qquad \text{Attained at 2-equal edge } \left(\frac{1}{2}, \frac{1}{2}, 0\right) \text{ (85 L0 steps)}.$$
3. **Regime 3 ($54 - 18 b^2 \le 36 a \le 36 b + 72$):**
   $$J_{a, b}(x, y, z) \ge 1 - a - \frac{(b + 2 - a)^2}{2(b + 1)^2},$$
   a **nonlinear quadratic-in-$a$** lower bound, **attained at the asymmetric radical edge stationary point**
   $$\left(\frac{b + 1 + \sqrt{2 a + b^2 - 3}}{2(b + 1)},\;\; \frac{b + 1 - \sqrt{2 a + b^2 - 3}}{2(b + 1)},\;\; 0\right)$$
   certified via `RadicalLift` and `NonNegSquareDiff` (78 L0 steps).
4. **Regime 4 ($36 a \ge 36 b + 72$):**
   $$J_{a, b}(x, y, z) \ge 1 - a, \qquad \text{Attained at single-spike vertex } (1, 0, 0) \text{ (46 L0 steps)}.$$

**Pure-L0 proof structure:**
At the first-order transition $36 a = \tau_1(b)$, the exact two-family SOS identity holds with zero case splits:

$$36\left(J_{\tau_1/36, b} - \frac{(1 - b)^2 - \tau_1/9}{8}\right) = (1 + b)(11 - b)\sum_{\text{cyc}}(x - y)^2(x + y - z)^2 + 4(1 + b)(1 - 5 b)\sum_{\text{cyc}} x y (x - y)^2 \ge 0.$$

The upper endpoint $b \le 1/5$ is maximal for this two-family SOS identity (the submitted theorem proves the strict open range $-1 < b < 1/5$); for $5 b > 1$, the normalized edge-neighbor slice $(1, 1, t)/(2 + t)$ turns negative as $t \to 0^+$.
Note that writing $A = \sum_{\text{cyc}}(x-y)^2(x+y-z)^2$ and $B = \sum_{\text{cyc}} xy(x-y)^2$, the `7B1` quartic is $K = A/2 + B$, so the first-transition residual equals $9(1+b)^2 A + 4(1+b)(1-5b) K$ (a nonnegative linear combination of $A$ and $K$; to be weighed in Section 6).
Regime 1 adds $\frac{\tau_1 - 36 a}{108}\sum_{\text{cyc}}(x - y)^2 \ge 0$.
Regime 2 takes a convex combination of $a = \tau_1/36$ and $a = \tau_2/36$, divided by $(b + 1)(35 - 13 b) > 0$.
Regime 3 uses the exact single-square identity $2(b + 1)^2\big(J_{a, b} - (1 - a)\big) + (b + 2 - a)^2 = \big(2(b + 1)^2 q - (b + 2 - a)\big)^2 + 4(b + 1)^3(2 - b) x y z \ge 0$ where $q = x y + y z + z x$.
Regime 4 uses $J_{a, b} - (1 - a) = 2(a - b - 2) q + 2(b + 1)^2 q^2 + 2(1 + b)(2 - b) x y z \ge 0$.

**First-order vs second-order ($C^1$-smooth) phase transitions:**
- $\tau_1(b)$ is a first-order corner where both cross-threshold extensions fail (`disproved`).
- $\tau_2(b)$ and $\tau_3(b)$ are $C^1$-smooth second-order bifurcations: extending the linear bounds (`R2` past $\tau_2$, or `R4` below $\tau_3$) is false (`disproved`). Two standalone pure-L0 proofs (`verify::verify_proof`, 9 + 9 = 18 L0 steps) certify $C_2(a, b) > C_3(a, b)$ for $36 a < \tau_2(b)$ and $C_4(a, b) > C_3(a, b)$ for $36 a > \tau_3(b)$. (Comparing $C_1(a, b) > C_3(a, b)$ inside Regime 1 requires an additional external derivative argument: at $a_1 = \tau_1/36$, $C_1(a_1) = C_2(a_1) > C_3(a_1)$ and $\partial_a(C_1 - C_3) = \frac{2}{3} - \frac{b+2-a}{(b+1)^2} < 0$ for $a \le a_1$.)

Total piecewise replay: **290 L0 steps**, **27.5 ms**.

### 4.2 Theorem 7C2 — 4-Variable Four-Stratum Simplex $K = 4$ Envelope (`proved`)

Global parameter domain: $b > 0$ (and $a \in \mathbb{R}$ unconstrained).
State domain: $x \ge 0$, $y \ge 0$, $z \ge 0$, $w \ge 0$, $x + y + z + w = 1$.
Objective:

$$\Psi_{a, b}(x, y, z, w) = (x^3 + y^3 + z^3 + w^3) - a(x^2 + y^2 + z^2 + w^2) + b x y z w.$$

Exhaustive chain partition (`ExhaustiveChainSplit`): `phase_expr = 192*a`, `thresholds = [112 - 9*b, 160, 288]` (equivalently $a$ across $\frac{7}{12} - \frac{3 b}{64} < \frac{5}{6} < \frac{3}{2}$).
The two `ordering_certs` prove $112 - 9 b \le 160$ via $48 + 9 b > 0$ and $160 \le 288$ via $128 > 0$ (8 L0 steps total).

1. **Regime 1 ($192 a \le 112 - 9 b$):**
   $$\Psi_{a, b} \ge \frac{16 - 64 a + b}{256}, \qquad \text{Attained at 4-equal center } \left(\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4}\right) \text{ (95 L0 steps)}.$$
2. **Regime 2 ($112 - 9 b \le 192 a \le 160$):**
   $$\Psi_{a, b} \ge \frac{1 - 3 a}{9}, \qquad \text{Attained at 3-equal face } \left(\frac{1}{3}, \frac{1}{3}, \frac{1}{3}, 0\right) \text{ (158 L0 steps)}.$$
3. **Regime 3 ($160 \le 192 a \le 288$):**
   $$\Psi_{a, b} \ge \frac{1 - 2 a}{4}, \qquad \text{Attained at 2-equal edge } \left(\frac{1}{2}, \frac{1}{2}, 0, 0\right) \text{ (108 L0 steps)}.$$
4. **Regime 4 ($192 a \ge 288$):**
   $$\Psi_{a, b} \ge 1 - a, \qquad \text{Attained at 1-spike vertex } (1, 0, 0, 0) \text{ (49 L0 steps)}.$$

**Pure-L0 proof structure (zero case splits across all 4 regimes):**
Let $B_2 = \sum_{6\text{ pairs}}(u - v)^2(2 u + 2 v - r - s)^2$, $B_3 = \sum_{6\text{ pairs}} u v (u - v)^2$, and $B_4 = \sum_{6\text{ pairs}}(u - v)^2(r - s)^2$.
- At $a = \frac{7}{12} - \frac{3 b}{64}$, two exact degree-4 symmetric SOS identities hold on $p_1 = 1$:
  $$2 p_1(12 p_3 - 7 p_2 p_1 + p_1^3) = B_2 + 12 B_3 + 3 B_4 \ge 0, \qquad 6(3 p_2 p_1^2 - p_1^4 + 64 x y z w) = B_2 + 20 B_3 + 11 B_4 \ge 0.$$
- At $a = 5/6$, the interior 3-equal/2-equal transition uses the 17-term degree-5 symmetric SOS identity:
  $$p_1^2(6 p_3 - 5 p_2 p_1 + p_1^3) = 2\sum_{4} u\big(u^2 - u(v + r + s) + v r + v s + r s\big)^2 + 3\sum_{12} u (v - r)^2(u - v - r)^2 + 30 x y z w p_1 \ge 0.$$
- At $a = 3/2$, $p_3 - \frac{3}{2} p_2 + \frac{1}{2} + b x y z w = 3 e_3 + b x y z w \ge 0$.
Regimes 1–4 follow by positive increments and convex combinations of these three exact SOS anchor identities. Total replay: **418 L0 steps**, **22.5 ms**.

---

## 5. Counterexample Verification and Negative Mutation Battery

### 5.1 Per-Regime Bound Perturbations and Tightened Counterexamples (20 Regimes)

Every single regime across all 6 theorems (20 regimes total) was tested under $\pm 1/1000$ constant perturbations through `verify_partitioned_piecewise_sharp`:
1. **Loosened mutation (`-1/1000`):** Supply a valid pure-L0 universal `bound_cert` for the loosened goal and confirm rejection strictly in the sharpness check (`EqualityProofFailed` for `Attained`, `SqueezeProofFailed` for `BoundaryLimit`). **20 / 20 rejected.**
2. **Tightened mutation (`+1/1000`):** Confirm rejection with `BoundProofFailed` (**20 / 20 rejected**) and independently disprove the tightened inequality via exact 128-bit `verify::verify_counterexample` (**20 / 20 `disproved`**).

### 5.2 Cross-Threshold Regime-Extension Counterexamples (All 14 Transitions)

Across the 14 ordered regime boundaries (2 each in `7A1`, `7A2`, `7B1`, `7B2`; 3 each in `7C1`, `7C2`):
- **12 first-order corner transitions** (both directions tested = **24** exact 128-bit counterexamples): extending Regime $j$'s bound past $\tau_j$ into Regime $j + 1$, and extending Regime $j + 1$'s bound below $\tau_j$ into Regime $j$, are all independently verified as FALSE (`disproved`, **24 / 24**).
- **2 second-order $C^1$-smooth bifurcations** (`7C1` at $\tau_2(b)$ and $\tau_3(b)$): extending the adjacent linear bounds (`R2` past $\tau_2$ into `R3`, and `R4` below $\tau_3$ into `R3`) are independently disproved via exact `BigRational` counterexamples with 128-bit interval precision (**2 / 2 `disproved`**), while two standalone pure-L0 proofs (`verify_proof`, **9 + 9 = 18 L0 steps**, `proved`) certify $C_2 > C_3$ for $36 a < \tau_2(b)$ and $C_4 > C_3$ for $36 a > \tau_3(b)$.

Total exact 128-bit counterexamples verified (`disproved`): **46 / 46** (**20** tightened + **26** cross-threshold).

### 5.3 `ExhaustiveChainSplit` Structural Negative Mutations (15 Mutations)

| Structural Mutation Tested | Target | Rejected | Kernel Error Variant |
|---|---|---:|---|
| Inverted thresholds / `ordering_certs` (swap $\tau_1, \tau_2$) | `7A1` | Yes | `ThresholdOrderingProofFailed` |
| Inverted symbolic quadratic `ordering_certs` (swap $\tau_2, \tau_3$) | `7C1` | Yes | `ThresholdOrderingProofFailed` |
| Missing `ordering_cert` count mismatch (1 instead of 2) | `7C1` | Yes | `OrderingCertCountMismatch` |
| Missing interior upper bound (drop $b \le 2 a - 1$) | `7A1` R2 | Yes | `RegimeCoverageGap` |
| Missing interior lower bound (drop $192 a \ge \tau_1$) | `7C2` R2 | Yes | `RegimeCoverageGap` |
| Strict-strict boundary gap (`<` vs `>`) at $\tau_1 = 1$ | `7A1` | Yes | `RegimeCoverageGap` |
| Strict-strict boundary gap (`<` vs `>`) at $\tau_2 = a - 1$ | `7A2` | Yes | `RegimeCoverageGap` |
| Strict-strict boundary gap (`<` vs `>`) at $\tau_1 = 1$ | `7B1` | Yes | `RegimeCoverageGap` |
| Strict-strict boundary gap (`<` vs `>`) at $\tau_2 = 5$ | `7B2` | Yes | `RegimeCoverageGap` |
| Strict-strict boundary gap (`<` vs `>`) at $\tau_2 = 54 - 18 b^2$ | `7C1` | Yes | `RegimeCoverageGap` |
| Strict-strict boundary gap (`<` vs `>`) at $\tau_3 = 288$ | `7C2` | Yes | `RegimeCoverageGap` |
| Mismatched regime objective LHS | `7B1` R2 | Yes | `RegimeProblemMismatch` |
| Mismatched regime objective LHS (drop $+ b x y z w$) | `7C2` R3 | Yes | `RegimeProblemMismatch` |
| Fewer than 3 regimes ($K = 2$) under `ExhaustiveChainSplit` | `7A1` | Yes | `RegimeCoverageGap` |
| Threshold count mismatch ($K = 4$ with 2 thresholds) | `7C1` | Yes | `RegimeCoverageGap` |

**Combined mutation result:** **55 / 55** rejected (**0** accepted, **100%** rejection rate).

---

## 6. Independent Prior-Art Audit (`Gemini Helium (High)`, `2027-01-01`)

- **Audit date:** `2027-01-01`
- **Queries executed:** `47` `search_web` queries (verbatim metadata/abstracts only).
- **Evidence discipline:** No novelty claim is made for any theorem in Families `7A`, `7B`, or `7C`. All six theorems remain conservatively classified as **`known method, exact-form priority unresolved`**.

### 6.1 Verdict Summary

| ID | Verdict | Exact Web Match? | Closest Verified Prior Art | Notable Special Cases & Reductions |
|---|---|---|---|---|
| **7A1** | `known method, exact-form priority unresolved` | No | Shapiro (1954), Diananda/Mordell/Troesch cyclic sums; Sadov (`arXiv:1509.01578`, `arXiv:2212.05968`); Mitrinović–Vasić (1970); Czarnecki–Kiciński (`arXiv:2004.08882`) | $a = b = 1$ gives the identity $1$; $a = b > 1$ lies in Regime 2 with bound $4/(1 + 3a)$. |
| **7A2** | `known method, exact-form priority unresolved` | No | Sadov (`arXiv:2106.10877`, graphic sums with nonlinear denominators); standard square-root substitution + CS/SOS | No indexed special-case match found. |
| **7B1** | `known method, exact-form priority unresolved` | No | Nesbitt/Shapiro cyclic family; square-root substitution + CS/Schur-SOS | $b = 0$ gives the standard cyclic family $\sum x/(x+a(y+z))$ (scaling to Nesbitt as $a\to\infty$). Regime 1 ($b/2 < a \le 1$) satisfies $N_{a,b} > 1$ directly since each denominator is $< x+y+z$. |
| **7B2** | `known method, exact-form priority unresolved` | No | **USAMO 2003 Problem 5** (Feng & Andreescu: same denominator at $c=2$ with different numerator) | Integer cases $c \in \{1, 2, 4, 5, 8\}$ give rational bounds $2, 5/3, 7/5, 4/3, 1$. Note Regime 3 ($c \ge 5$) also follows by Jensen from $c = 5$. |
| **7C1** | `known method, exact-form priority unresolved` | No | Timofte (2003, *J. Math. Anal. Appl.* 284(1):174–190), Riener (2012, *J. Pure Appl. Algebra* 216(4):850–856), Cîrtoaje (2007, *JIPAM* 8(1) Art. 15) | Half-degree principle explains extrema with $\le 2$ distinct positive coordinates. First-transition residual decomposes as $9(1+b)^2 A + 4(1+b)(1-5b) K$ using `7B1`'s quartic $K$. |
| **7C2** | `known method, exact-form priority unresolved` | No | Timofte (2003), Riener (2012), Cîrtoaje (2007) | $b = 0$ gives secant-slope thresholds $a_k = \frac{2k+1}{k(k+1)} \in \{7/12, 5/6, 3/2\}$; adding $+bxyzw$ shifts only the interior threshold to $7/12 - 3b/64$. |

### 6.2 Coverage Caveats

Print monographs (Mitrinović–Vasić 1970, Mitrinović–Pečarić–Fink, Cîrtoaje's books, Pham Kim Hung *Secrets in Inequalities*), paywalled/scanned back-issues (*Crux Mathematicorum*, *JMI*, *RMM*, *Kvant*, older *JIPAM* PDFs), and variable/parameter-aliased forum threads (AoPS, Math.SE) are not exhaustively indexed by `search_web`. Absence of an exact web match does **not** prove priority.

---

## 7. Reproduction Commands

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt -p discover -- --check
cargo clippy --offline -p discover --bin sharp_stage7 -- -D warnings
cargo run --release --offline -p discover --bin sharp_stage7
```
