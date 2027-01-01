# Track A Stage 5 Sharp Parametric Inequality Discoveries

Report date: `2027-01-01`.
Scope: Milestone M5 Target 5.1 (Track A 2-variable homogeneous and cyclic 3-variable sharp parametric inequalities, pure-L0 certification, and perturbation mutation tests).
Source binary: [sharp_stage5.rs](../crates/discover/src/bin/sharp_stage5.rs) (zero references to `benchmarks/`, zero `.unwrap()` or `.expect()` calls).
Trusted verifier: [sharp_param.rs](../crates/verify/src/sharp_param.rs) (`verify::sharp_param`, 100% pure Rust, zero C dependencies, zero floating-point accept or reject decisions).

This report separates verified facts, numerical screening results, and literature audit verdicts.
Every evidence level is strict and unmerged (`proved`, `disproved`, `numeric`, `known`, `checked`, `unknown`).
Independent prior-art verdicts from the 68-query `Gemini Helium (High)` audit (`2027-01-01`) are recorded in Section 6.

---

## 1. Executive Summary

The binary [sharp_stage5.rs](../crates/discover/src/bin/sharp_stage5.rs) runs leak-free numerical scans (`numeric`), constructs minimal L0 DAG certificates (`ProofCert`), replays each theorem through `verify::sharp_param::{verify_sharp_parametric, verify_piecewise_sharp}` (`proved`), and executes loosened, tightened, counterexample (`disproved`), coverage-gap, and same-problem-mismatch mutations.

**Measured verification results (`cargo run --release --offline -p discover --bin sharp_stage5`, 32 threads, `PolyLimits::default()`):**

| Family | Theorem ID | Domain and Parameters | Sharpness Certification | Evidence Level | L0 Steps | Replay Time | Novelty Verdict (`2027-01-01`) |
|---|---|---|---|---|---:|---:|---|
| **5A** | **5A1** (Cyclic `[1/1]` Padé-radical) | $-1 < a < 1$; $x,y,z > 0$ | Dual: `Attained` at $(1,1,1)$ + `BoundaryLimit` ($q=2$, $K=\frac{32}{1+a}$) along $(1,t,t)$ | `proved` | 141 + 249 | 16.6 ms + 30.4 ms | **`known method, exact-form priority unresolved`** |
| **5A** | **5A1-Excess** (Strict excess over Jensen) | $-1 < a < 1$; `(1,2,3)` and ray `(1,t,t)` ($0<t<1$) | Symbolic strict positivity (`verify::verify_proof`) | `proved` | 36 + 24 | < 1.0 ms | **`known method, exact-form priority unresolved`** |
| **5A** | **5A2** (Cyclic normalized single-fraction) | $-1 < a < 1$; $x,y,z > 0$ | Dual: `Attained` at $(1,1,1)$ + `BoundaryLimit` ($q=1$, $K=12$) along $(1,t,t)$ | `proved` | 133 + 176 | 3.8 ms + 4.7 ms | **`known method, exact-form priority unresolved`** |
| **5A** | **5A3** (Cyclic quadratic-form radical) | $-1 < a < 1$; $x,y,z > 0$ | Dual: `Attained` at $(1,1,1)$ + `BoundaryLimit` ($q=1$, $K=6$) along $(1,t,t)$ | `proved` | 610 + 655 | 20.0 ms + 20.4 ms | **`known method, exact-form priority unresolved`** |
| **5A** | **5A4** ($a = -1/2$ cyclic `[2/2]` Padé) | Fixed $a = -1/2$; $x,y,z > 0$ | Dual: `Attained` at $(1,1,1)$ + `BoundaryLimit` ($q=2$, $K=1$) along $(1,t,t)$ | `proved` | 188 + 295 | 19.5 ms + 25.6 ms | **`known method, exact-form priority unresolved`** |
| **5B** | **5B1** (2-var asymmetric quad-denom envelope) | $a, b > 0$; $x, y > 0$ | `ExhaustiveBinarySplit` at $a^2+3ab+4b^2 = a+4b$: Regime 1 `Attained` at $(1,1)$; Regime 2 `Attained` at interior double-root $(x^*, 2ab)$ | `proved` | 44 + 298 (342) | 56.5 ms | **`unresolved`** |
| **5B** | **5B2** (3-var cyclic 2-param envelope) | $a, b > 0$; $x, y, z > 0$ | `ExhaustiveBinarySplit` at $a + b = 2$: Regime 1 `Attained` at $(1,1,1)$; Regime 2 `BoundaryLimit` ($q=1$, $K=\frac{24}{ab}$) along $(1,t,t^2)$ | `proved` | 64 + 185 (249) | 12.6 ms | **`known method, exact-form priority unresolved`** ($(1,1)$, $(2,0)$ `known`) |
| **5C** | **5C1** (Lehmer-3 ratio upper envelope) | $a > 0$; $x > y > 0$ | `ExhaustiveBinarySplit` at $a = 3$: Regime 1 `BoundaryLimit` ($q=2$, $K=10$) along $((1+s)^2,1)$; Regime 2 `BoundaryLimit` ($q=1$, $K=4a$) along $(1,s^2)$ | `proved` | 98 + 101 (199) | 8.5 ms | **`known method, exact-form priority unresolved`** |
| **5C** | **5C2** (Contraharmonic ratio lower envelope) | $p \ge 1/2$; $x > y > 0$ | `ExhaustiveBinarySplit` at $2(p-1)^2 = 1$ ($p^* = 1+\frac{\sqrt{2}}{2}$): Regime 1 `BoundaryLimit` ($q=1$, $K=8$) along $(1,s^2)$; Regime 2 `BoundaryLimit` ($q=2$, $K=4p$) along $((1+s)^2,1)$ | `proved` | 164 + 193 (357) | 23.0 ms | **`known method, exact-form priority unresolved`** ($p=2$ `known`) |
| **5C** | **5C3** (Lehmer-3 lower interpolation) | $0 < a \le 1$; $x, y > 0$ | Dual: `Attained` at $(1,1)$ + `BoundaryLimit` ($q=1$, $K=2$) along $(1,s^2)$ | `proved` | 38 + 73 | 1.1 ms + 1.8 ms | **`known method, exact-form priority unresolved`** ($a=1$ `known`) |

**Measured totals:**
- Families certified: **3** (`5A`, `5B`, `5C`).
- Distinct theorems certified: **9** (`5A1`, `5A2`, `5A3`, `5A4`, `5B1`, `5B2`, `5C1`, `5C2`, `5C3`) plus **2** standalone symbolic strict-excess proofs (`5A1-Excess`).
- Pure-L0 sharp certificates replayed: **18** (10 single-regime certificates + 4 exhaustive binary-split piecewise theorems covering 8 regimes).
- Total L0 kernel steps replayed: **3,765** (**0** false proofs).
- Perturbation and structural mutations tested and rejected: **41 / 41** (100% rejected).
- Exact counterexample disproofs of tightened goals (`verify::verify_counterexample`): **18 / 18** (`disproved`).
- End-to-end wall time: **0.65 s**.

---

## 2. Family 5A — Cyclic 3-Variable Composed Padé-Radical Inequalities

Let $x, y, z > 0$, $-1 < a < 1$, and $c = \sqrt{\frac{1 + a}{2}} \in (0, 1)$.
The trivial linear Jensen lower bound for the cyclic sum is:

$$\sum_{\text{cyc}} \sqrt{x^2 + 2 a x y + y^2} \ge 2 c (x + y + z).$$

Here $\sum_{\text{cyc}}$ denotes the cyclic sum over the three ordered pairs $(x, y)$, $(y, z)$, and $(z, x)$.
The screening scan (`numeric` evidence only) tests 133 parameter-state samples across $a \in \{-0.9, -0.8, \dots, 0.9\}$ and 7 asymmetric positive triples.
At all 133 samples, `5A1`, `5A2`, and `5A3` strictly exceed the linear Jensen bound and stay at or below the exact cyclic sum.
The maximum sampled relative error is $8.106 \times 10^{-2}$ for `5A1` across all sampled $a$, and $2.941 \times 10^{-4}$ for `5A4` at $a = -1/2$.
At $(x, y, z) = (1, 2, 3)$ and $a = -1/2$, the numerical excess of `5A1` over the Jensen bound $6$ is $0.9612$.

### 2.1 Theorem 5A1 — Cyclic 3-Variable Composed `[1/1]` Padé-Radical Lower Bound (`proved`)

For all $-1 < a < 1$ and $x, y, z > 0$:

$$\sum_{\text{cyc}} \sqrt{x^2 + 2 a x y + y^2} \ge \sum_{\text{cyc}} \left(c(x + y) + \frac{2(1 - c)(x - y)^2 (x + y)}{(1 + c)(x + y)^2 + (1 - c)(x - y)^2}\right).$$

- **Pure-L0 proof structure:** Lifts $c = \sqrt{(1 + a)/2}$ and the three cyclic radicals $r_{xy}, r_{yz}, r_{zx}$. For each pair $(u, v)$, proves $r_{uv} D_{uv} - N_{uv} \ge 0$ via `NonNegSquareDiff` from the exact remainder identity $r_{uv}^2 D_{uv}^2 - N_{uv}^2 = 16(1 - c)^3(1 + c) u^2 v^2 (u - v)^2 \ge 0$ modulo $2 c^2 = 1 + a$. Multiplies each pair gap by the other two positive denominators and sums (total cleared polynomial degree 11).
- **Dual sharpness (`proved`):**
  1. `Attained` at $(x, y, z) = (1, 1, 1)$ (141 L0 steps, 16.6 ms).
  2. `BoundaryLimit` along $(x, y, z) = (1, t, t)$ for $0 < t \le 1$ with quadratic squeeze rate $q = 2$ and $K(a) = \frac{32}{1 + a}$ (249 L0 steps, 30.4 ms). The $(y, z)$ term vanishes identically via $r_{yz} = 2 c t$, and the two $(1, t)$ pairs double the single-pair quadratic squeeze.
- **Symbolic strict improvement over linear Jensen (`proved`):**
  1. At $(x, y, z) = (1, 2, 3)$ for all $-1 < a < 1$, the excess over $2 c (x + y + z)$ equals $\frac{6(1 - c)}{9(1 + c) + (1 - c)} + \frac{10(1 - c)}{25(1 + c) + (1 - c)} + \frac{32(1 - c)}{16(1 + c) + 4(1 - c)} > 0$ (36 L0 steps).
  2. Along the parametric ray $(x, y, z) = (1, t, t)$ for all $-1 < a < 1$ and $0 < t < 1$, the excess equals $\frac{4(1 - c)(1 - t)^2(1 + t)}{(1 + c)(1 + t)^2 + (1 - c)(1 - t)^2} > 0$ (24 L0 steps).

### 2.2 Theorem 5A2 — Purely Cyclic Normalized Single-Fraction Sharp Lower Bound (`proved`)

For all $-1 < a < 1$ and $x, y, z > 0$:

$$\sum_{\text{cyc}} \sqrt{x^2 + 2 a x y + y^2} \ge 2 c (x + y + z) + (1 - c)\frac{(x - y)^2 + (y - z)^2 + (z - x)^2}{x + y + z}.$$

- **Pure-L0 proof structure:** For each pair $(u, v)$ with third variable $w$, proves both $r_{uv} - c(u + v) \ge 0$ and the secant-chord bound $r_{uv}(u + v) - c(u + v)^2 - (1 - c)(u - v)^2 \ge 0$ via the square difference $4(1 - c)^2 u v (u - v)^2 \ge 0$. Adds $w (r_{uv} - c(u + v)) \ge 0$ and sums cyclically.
- **Rationalized specialization at $a = -1/2$ ($c = 1/2$):** Yields the purely rational lower bound $\sum_{\text{cyc}} \sqrt{x^2 - x y + y^2} \ge \frac{2(x^2 + y^2 + z^2) + x y + y z + z x}{x + y + z}$.
- **Dual sharpness (`proved`):**
  1. `Attained` at $(1, 1, 1)$ (133 L0 steps, 3.8 ms).
  2. `BoundaryLimit` along $(1, t, t)$ for $0 < t \le 1$ with $q = 1$ and pure constant rate $K = 12$ (176 L0 steps, 4.7 ms). The constant $(1 - c)$ cannot be increased because both sides converge to $2$ as $t \to 0^+$.

### 2.3 Theorem 5A3 — Cyclic 3-Variable Sharp Quadratic-Form Radical Lower Bound (`proved`)

For all $-1 < a < 1$ and $x, y, z > 0$:

$$\sum_{\text{cyc}} \sqrt{x^2 + 2 a x y + y^2} \ge \sqrt{4(x^2 + y^2 + z^2) + 2(3 a + 1)(x y + y z + z x)}.$$

- **Pure-L0 proof structure:** Uses the exact identity $(x^2 + 2 a x y + y^2)(y^2 + 2 a y z + z^2) - \big(y^2 + a y (x + z) + x z\big)^2 = (1 - a^2) y^2 (x - z)^2 \ge 0$. Because $B_y = y^2 + a y (x + z) + x z$ can be negative when $a < 0$, the proof uses a 3-deep `CaseSplitCert` over $(B_y, B_z, B_x)$. On each non-negative branch `NonNegSquareDiff` gives $r_{xy} r_{yz} \ge B_y$, and on each non-positive branch `AddNonNeg` gives $r_{xy} r_{yz} - B_y > 0$. Summing cyclically and applying `NonNegSquareDiff` closes the radical goal.
- **Rationalized specialization at $a = -1/2$:** Gives the sharp constant $\sum_{\text{cyc}} \sqrt{x^2 - x y + y^2} \ge \sqrt{4(x^2 + y^2 + z^2) - (x y + y z + z x)}$.
- **Dual sharpness (`proved`):**
  1. `Attained` at $(1, 1, 1)$ (610 L0 steps across 8 case-split leaves, 20.0 ms).
  2. `BoundaryLimit` along $(1, t, t)$ for $0 < t \le 1$ with $q = 1$ and constant rate $K = 6$, proved via $r_1 \le 1 + t$, $r_2 \le 2 t$, and $r_{\text{rhs}}^2 - 4(1 - t)^2 = 6(a + 1)(2 t + t^2) > 0$ (655 L0 steps, 20.4 ms).

### 2.4 Theorem 5A4 — Rationalized $a = -1/2$ Cyclic `[2/2]` Hermite–Padé Bound (`proved`)

For all $x, y, z > 0$:

$$\sum_{\text{cyc}} \sqrt{x^2 - x y + y^2} \ge \sum_{\text{cyc}} \frac{(x + y)\big(6 x^4 - 3 x^3 y + 10 x^2 y^2 - 3 x y^3 + 6 y^4\big)}{2\big(3 x^4 + 3 x^3 y + 4 x^2 y^2 + 3 x y^3 + 3 y^4\big)}.$$

- **Pure-L0 proof structure:** Specializing the `[2/2]` Hermite–Padé lower bound to $a = -1/2$ ($c = 1/2 \in \mathbb{Q}$) eliminates all parameter radicals from the right-hand side. Each pair satisfies $r_{uv}^2 D_{uv}^2 - N_{uv}^2 = 3 u^2 v^2 (u - v)^6 \ge 0$ (degree 10). Clearing all three cyclic denominators reaches degree 13 (within `PolyLimits::default()` limit 24).
- **Dual sharpness (`proved`):**
  1. `Attained` at $(1, 1, 1)$ (188 L0 steps, 19.5 ms).
  2. `BoundaryLimit` along $(1, t, t)$ for $0 < t \le 1$ with quadratic squeeze rate $q = 2$ and constant rate $K = 1$ (295 L0 steps, 25.6 ms).

---

## 3. Family 5B — Asymmetric 2-Variable Homogeneous and Cyclic 3-Variable Rational Envelopes

The discovery scan (`numeric` evidence only) tests 49 $(a, b)$ pairs in $\{0.2, 0.4, 0.5, 0.75, 1.0, 1.25, 1.8\}^2$ for both `5B1` and `5B2`.
All 49 pairs match the exact piecewise theoretical infima for both theorems.

### 3.1 Theorem 5B1 — Asymmetric 2-Variable Quadratic-Denominator Piecewise Envelope (`proved`)

Global parameter domain: $a > 0$, $b > 0$.
State domain: $x > 0$, $y > 0$.
Objective:

$$F_{a, b}(x, y) = \frac{x^2}{x^2 + a x y + b y^2} + \frac{y^2}{y^2 + a y x + b x^2}.$$

**Key discovery (curved quadratic phase boundary):**
Evaluating $F_{a, b}$ only at symmetry $x = y$ ($\frac{2}{1 + a + b}$) and at the boundary $y/x \to 0^+$ ($1$) suggests the incorrect transition $a + b = 1$.
For example, at $(a, b) = (1/2, 1/2)$ where $a + b = 1$, both symmetric and boundary values equal $1$, yet the global minimum drops strictly below $1$ to $\frac{18 - 8\sqrt{2}}{7} \approx 0.95518$ (measured dip $0.04482$) at the asymmetric point $x/y + y/x = 2 + 2\sqrt{2}$.

The exact exhaustive binary split (`PiecewiseCoverage::ExhaustiveBinarySplit`) occurs along the curved quadratic phase boundary `split_expr = a^2 + 3*a*b + 4*b^2`, `split_threshold = a + 4*b`:

1. **Regime 1 ($a^2 + 3 a b + 4 b^2 \ge a + 4 b$):**
   $$F_{a, b}(x, y) \ge \frac{2}{1 + a + b}, \qquad \text{Attained at } (x, y) = (1, 1).$$
   Pure-L0 proof derives $a + b - 1 > 0$ from $(a + 4 b)(a + b - 1) = (a^2 + 3 a b + 4 b^2 - a - 4 b) + 2 a b > 0$ and closes the cleared numerator as $(x - y)^2\big(b(a + b - 1)(x - y)^2 + (a^2 + 3 a b + 4 b^2 - a - 4 b) x y\big) \ge 0$ (44 L0 steps).

2. **Regime 2 ($a^2 + 3 a b + 4 b^2 < a + 4 b$):**
   Let $s = \sqrt{(1 + b)^2 - a^2}$. Then:
   $$F_{a, b}(x, y) \ge \frac{1 - 3 b + s}{(1 - b)(1 - b + s)},$$
   **attained at the exact homogeneous asymmetric interior double-root contact**
   $$\big(x^*(a, b),\; y^*(a, b)\big) = \left(1 - a^2 - b^2 + (1 - b) s + \sqrt{\big(1 - a^2 - b^2 + (1 - b) s\big)^2 - 4 a^2 b^2},\;\; 2 a b\right).$$
   Pure-L0 proof derives $1 - b > 0$ via $(1 - b)(a + 4 b) = D + a^2 + 2 a b > 0$ and $1 + b - a > 0$ via $(1 + b - a)(a + 4 b) = D + 8 b^2 > 0$ (where $D = a + 4 b - a^2 - 3 a b - 4 b^2 > 0$).
   The universal bound uses the single-square double-root identity:
   $$a^2 \cdot \text{Num}\!\left(F_{a, b} - C_2\right) = (1 + b - s)\Big(a b (x^2 + y^2) - \big(1 - a^2 - b^2 + (1 - b) s\big) x y\Big)^2 \ge 0 \pmod{s^2 = (1 + b)^2 - a^2}.$$
   The attainment witness uses a sequential nested `RadicalLift` for $s$ and $r = \sqrt{T^2 - 4 a^2 b^2}$, proved positive under a 1-deep `CaseSplitCert` on $(a + b)^2 - 1$ via $(1 - b)^2 s^2 - ((a + b)^2 - 1)^2 = a (1 + a + b) D > 0$ (298 L0 steps).

Total piecewise replay: **342 L0 steps**, **56.5 ms**.

### 3.2 Theorem 5B2 — Complete 2-Parameter 3-Variable Cyclic Piecewise Envelope (`proved`)

Global parameter domain: $a > 0$, $b > 0$.
State domain: $x > 0$, $y > 0$, $z > 0$.
Objective:

$$H_{a, b}(x, y, z) = \frac{x}{x + a y + b z} + \frac{y}{y + a z + b x} + \frac{z}{z + a x + b y}.$$

Exact exhaustive binary split (`PiecewiseCoverage::ExhaustiveBinarySplit`) at `split_expr = a + b`, `split_threshold = 2`:

1. **Regime 1 ($a + b \ge 2$):**
   $$H_{a, b}(x, y, z) \ge \frac{3}{1 + a + b}, \qquad \text{Attained at } (x, y, z) = (1, 1, 1).$$
   Pure-L0 proof multiplies the cleared numerator by $Q = \sum_{\text{cyc}} x d_1 > 0$ and uses the weighted Cauchy–Schwarz SOS identity $(1 + a + b)\sum_{\text{cyc}} x y d_3 (d_2 - d_1)^2 + \frac{a + b - 2}{2} d_1 d_2 d_3 \sum_{\text{cyc}}(x - y)^2 \ge 0$, followed by `DivPosFactor` by $Q$ (64 L0 steps).

2. **Regime 2 ($a + b < 2$):**
   $$H_{a, b}(x, y, z) \ge 1,$$
   unattained on the open orthant and certified via `BoundaryLimit` along $(x, y, z) = (1, t, t^2)$ ($0 < t \le 1$, $q = 1$, $K(a, b) = \frac{24}{a b}$).
   Pure-L0 proof derives $1 - a b > 0$ from $4(1 - a b) = (a - b)^2 + (2 - a - b)(2 + a + b) > 0$, lifts $u = x^{1/3}, v = y^{1/3}, w = z^{1/3}$ (`degree: 3` `RadicalLift`) to certify $M_1 - 3 x y z \ge 0$ and $M_2 - 3 x y z \ge 0$, and closes the exact numerator identity:
   $$\text{Num}(H_{a, b} - 1) = (1 - a b)\big(a (M_1 - 3 x y z) + b (M_2 - 3 x y z)\big) + (1 + a + b)^2 (2 - a - b) x y z > 0$$
   where $M_1 = x^2 y + y^2 z + z^2 x$ and $M_2 = x y^2 + y z^2 + z x^2$ (185 L0 steps).

Total piecewise replay: **249 L0 steps**, **12.6 ms**.

---

## 4. Family 5C — Joint Compensating 2-Variable Symmetric Mean Bounds

For $x, y > 0$, denote the standard bivariate symmetric means:
- Arithmetic mean $A = \frac{x + y}{2}$, geometric mean $G = \sqrt{x y}$, root-mean-square $Q = \sqrt{\frac{x^2 + y^2}{2}}$.
- Contraharmonic mean $C = \frac{x^2 + y^2}{x + y}$ (order-2 Lehmer mean) and order-3 Lehmer mean $L_3 = \frac{x^3 + y^3}{x^2 + y^2}$.

All three theorems below use pure-L0 proofs and rationalized zero-radical or low-degree approach curves $((1 + s)^2, 1)$ and $(1, s^2)$.

### 4.1 Theorem 5C1 — Piecewise Sharp Lehmer-3 Mean Ratio Envelope vs $(C, A, G)$ (`proved`)

Global parameter domain: $a > 0$.
State domain: $x > 0$, $y > 0$, $x > y$ (so $A - G > 0$).
Objective (written in `>=` form so both regimes share the identical objective left-hand side required by `verify_piecewise_sharp`):

$$\Psi_a(x, y) = \frac{a\,\frac{x^2 + y^2}{x + y} + (1 - a)\,\frac{x + y}{2} - \frac{x^3 + y^3}{x^2 + y^2}}{\frac{x + y}{2} - \sqrt{x y}}.$$

Equivalently, $\frac{L_3 - a C - (1 - a) A}{A - G} \le \max(4 - 2 a,\; 1 - a)$.
Exact exhaustive binary split (`PiecewiseCoverage::ExhaustiveBinarySplit`) at `split_expr = a`, `split_threshold = 3`:

1. **Regime 1 ($0 < a < 3$):**
   $$\Psi_a(x, y) \ge 2 a - 4,$$
   certified via `BoundaryLimit` along the rationalized center curve $(x, y) = ((1 + s)^2, 1)$ ($0 < s \le 1$, quadratic squeeze $q = 2$, $K = 10$).
   Universal bound uses the exact factorization $\text{Num} = 2(x + y - 2 g)^2\big(2 a g^2 + 4 g (x + y) + (3 - a)(x + y)^2\big) > 0$ modulo $g^2 = x y$ (98 L0 steps).

2. **Regime 2 ($a \ge 3$):**
   $$\Psi_a(x, y) \ge a - 1,$$
   certified via `BoundaryLimit` along the rationalized boundary curve $(x, y) = (1, s^2)$ ($0 < s \le 1/2$, linear squeeze $q = 1$, $K(a) = 4 a$).
   Universal bound uses $\text{Num} = 2 g (x + y - 2 g)\big((x + y - 2 g)(2 a g + (a + 1)(x + y)) + (a - 3)(x + y)^2\big) > 0$ modulo $g^2 = x y$ (101 L0 steps).

Total piecewise replay: **199 L0 steps**, **8.5 ms**.

### 4.2 Theorem 5C2 — Piecewise Sharp Contraharmonic Mean Ratio Envelope vs $(Q, A, G)$ with Exact Irrational Threshold (`proved`)

Global parameter domain: $p \ge 1/2$.
State domain: $x > 0$, $y > 0$, $x > y$.
Objective:

$$\Theta_p(x, y) = \frac{\frac{x^2 + y^2}{x + y} - p\sqrt{\frac{x^2 + y^2}{2}} - (1 - p)\frac{x + y}{2}}{\frac{x + y}{2} - \sqrt{x y}}.$$

The exact phase transition occurs at the irrational point $p^* = 1 + \frac{\sqrt{2}}{2} \approx 1.70711$.
Because $p \ge 1/2 > 1 - \frac{\sqrt{2}}{2}$, the total-polynomial split `split_expr = 2*(p - 1)^2`, `split_threshold = 1` gives an exact exhaustive binary split (`PiecewiseCoverage::ExhaustiveBinarySplit`) of $p \ge 1/2$:

1. **Regime 1 ($p \ge 1/2$ and $2(p - 1)^2 \le 1$, i.e. $\frac{1}{2} \le p \le 1 + \frac{\sqrt{2}}{2}$):**
   $$\Theta_p(x, y) \ge 1 - (\sqrt{2} - 1) p,$$
   certified via `BoundaryLimit` along $(1, s^2)$ ($0 < s \le 1/2$, $q = 1$, $K = 8$; 164 L0 steps).

2. **Regime 2 ($p \ge 1/2$ and $2(p - 1)^2 > 1$, i.e. $p > 1 + \frac{\sqrt{2}}{2}$):**
   $$\Theta_p(x, y) \ge 2 - p,$$
   certified via `BoundaryLimit` along $((1 + s)^2, 1)$ ($0 < s \le 1$, quadratic squeeze $q = 2$, $K(p) = 4 p$; 193 L0 steps).

- **Pure-L0 proof core (both regimes):** Both bounds follow by affine linearity in $p$ from the single critical inequality at $p^* = 1 + \frac{\sqrt{2}}{2}$:
  $$2\big((x - y)^2 + \sqrt{2}(x + y)^2\big) + 2(2 - \sqrt{2})(x + y)\sqrt{x y} \ge 2(2 + \sqrt{2})(x + y)\sqrt{\frac{x^2 + y^2}{2}},$$
  which reduces via two `NonNegSquareDiff` steps to the exact single-term polynomial identity:
  $$\Big((2 - \sqrt{2})(x + y)\big((x - y)^2 + \sqrt{2}(x + y)^2\big)\Big)^2 - \Big(2\sqrt{x y}\big((x - y)^2 + 2(\sqrt{2} - 1)(x + y)^2\big)\Big)^2 = 2(x - y)^4 (x^2 + y^2) \ge 0.$$

Total piecewise replay: **357 L0 steps**, **23.0 ms**.

### 4.3 Theorem 5C3 — Dual-Sharp Parametric Lower Interpolation for Lehmer-3 Mean (`proved`)

For all $0 < a \le 1$ and $x, y > 0$:

$$\frac{x^3 + y^3}{x^2 + y^2} \ge a\,\frac{x^2 + y^2}{x + y} + (1 - a)\big(x + y - \sqrt{x y}\big).$$

- **Pure-L0 proof structure:** Exact factorization modulo $g^2 = x y$:
  $$(x^3 + y^3)(x + y) - a(x^2 + y^2)^2 - (1 - a)(x + y - g)(x^2 + y^2)(x + y) = g (x + y - 2 g)\big(2 a g^2 + g(x + y) + (1 - a)(x + y)^2\big) \ge 0.$$
- **Dual sharpness (`proved`):**
  1. `Attained` at $(x, y) = (1, 1)$ (38 L0 steps, 1.1 ms).
  2. `BoundaryLimit` along $(x, y) = (1, s^2)$ for $0 < s \le 1/2$ with $q = 1$ and constant rate $K = 2$ (73 L0 steps, 1.8 ms).

---

## 5. Mutation Testing and Counterexample Verification

Every theorem and every piecewise regime was subjected to $\pm 1/1000$ constant perturbations:
1. **Loosened mutation:** Relax the sharp constant by $1/1000$, supply a valid pure-L0 universal `bound_cert` for the relaxed goal, and verify that `verify_sharp_parametric` rejects the sharpness certificate (`EqualityProofFailed` for `Attained`, `SqueezeProofFailed` for `BoundaryLimit`).
2. **Tightened mutation:** Tighten the sharp constant by $1/1000$, verify that `verify_sharp_parametric` rejects with `BoundProofFailed`, and independently disprove the tightened goal using `verify::verify_counterexample` (`precision_bits = 128`).
3. **Piecewise structural mutations:** Introduce a coverage gap (`>=` replaced by `>`, or `<=` replaced by `<`) on each of the 4 piecewise theorems (`5B1`, `5B2`, `5C1`, `5C2`), and mutate the objective left-hand side of Regime 2 in `5B2` to test `RegimeProblemMismatch`.

| Test Target | Loosened Bound Rejected | Tightened Bound Rejected | Exact Counterexample Verified (`disproved`) |
|---|---|---|---|
| 5A1 Cyclic `[1/1]` (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,x,y,z)=(0,1,1,1)$ |
| 5A1 Cyclic `[1/1]` (`BoundaryLimit` $q=2$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(0, 1, 1/1000, 1/1000)$ |
| 5A2 Cyclic Norm (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(-1/2, 1, 1, 1)$ |
| 5A2 Cyclic Norm (`BoundaryLimit` $q=1$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(-1/2, 1, 10^{-4}, 10^{-4})$ |
| 5A3 Cyclic Quad (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(-1/2, 1, 1, 1)$ |
| 5A3 Cyclic Quad (`BoundaryLimit` $q=1$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(-1/2, 1, 10^{-4}, 10^{-4})$ |
| 5A4 $a=-1/2$ `[2/2]` (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(x,y,z)=(1,1,1)$ |
| 5A4 $a=-1/2$ `[2/2]` (`BoundaryLimit` $q=2$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1, 1/1000, 1/1000)$ |
| 5B1 Regime 1 (symmetric, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,b,x,y)=(1, 1, 1, 1)$ |
| 5B1 Regime 2 (interior double-root, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1/2, 1/2, 461/100, 1)$ |
| 5B2 Regime 1 ($a+b \ge 2$, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,b,x,y,z)=(2, 1, 1, 1, 1)$ |
| 5B2 Regime 2 ($a+b < 2$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1/2, 1/2, 1, 10^{-4}, 10^{-8})$ |
| 5C1 Regime 1 ($a < 3$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,x,y)=(1, 10201/10000, 1)$ |
| 5C1 Regime 2 ($a \ge 3$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(4, 1, 10^{-8})$ |
| 5C2 Regime 1 ($p \le p^*$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(p,x,y)=(1, 1, 10^{-8})$ |
| 5C2 Regime 2 ($p > p^*$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(2, 10201/10000, 1)$ |
| 5C3 Lehmer-3 (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,x,y)=(1/2, 1, 1)$ |
| 5C3 Lehmer-3 (`BoundaryLimit` $q=1$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1/2, 1, 10^{-6})$ |
| Coverage-gap mutations (`5B1`, `5B2`, `5C1`, `5C2`) | — | Yes (`RegimeCoverageGap`, 4/4) | N/A |
| Same-problem mismatch mutation (`5B2` Regime 2) | — | Yes (`RegimeProblemMismatch`, 1/1) | N/A |

**Result:** **41 / 41** mutations rejected, **18 / 18** tightened statements formally disproved (`disproved`), **0** false proofs.

---

## 6. Independent Strict Literature Audit (`Gemini Helium (High)`, `2027-01-01`)

An independent 68-query prior-art audit was executed by `Gemini Helium (High)` on `2027-01-01`.
All novelty verdicts below are strict.
No Stage 5 theorem receives an unqualified novelty claim.

### 6.1 Family-by-Family Prior Art and Verdicts

1. **Family 5A (`5A1`–`5A4` and `5A1-Excess`) — Cyclic 3-Variable Padé-Radical Inequalities:**
   - **Prior art:** Classical Minkowski and Jensen linear baselines at $a = 0$ and $a = 1/2$, the opposite-direction Cîrtoaje / Hlawka upper bound for $a = -1/2$ ($\sum_{\text{cyc}} \sqrt{x^2 - x y + y^2}$), standard two-point Padé approximation theory, and the exact $a = 1/2$ specialization of `5A3` already present in `benchmarks/suite6_lips.jsonl` (`567_pdf_P178`, `567NEQ_PDF/P178`, nonnegative variables).
   - **Exact difference:** Theorems `5A1` and `5A4` are direct cyclic sums of Stage 3 2-variable Hermite–Padé bounds; `5A2` uses a chord construction; `5A3` uses a quadratic-form argument (with $a = 1/2$ marked **`known`** via `567_pdf_P178`). All four certify dual `Attained` + `BoundaryLimit` sharpness in pure L0 across $-1 < a < 1$.
   - **Verdict:** **`known method, exact-form priority unresolved`** (`5A3` at $a = 1/2$ explicitly **`known`**).

2. **Theorem 5B1 — Asymmetric 2-Variable Quadratic-Denominator Piecewise Envelope:**
   - **Prior art:** Vasile Cîrtoaje (2007, *"The Equal Variable Method"*, *JIPAM*) for the general equal-variable optimization framework on symmetric rational expressions.
   - **Audit findings:** Zero matches were found across the 46 queries for the curved quadratic phase boundary $a^2 + 3 a b + 4 b^2 = a + 4 b$, the closed-form interior minimum $\frac{1 - 3 b + s}{(1 - b)(1 - b + s)}$ with $s = \sqrt{(1 + b)^2 - a^2}$, or the $(a, b) = (1/2, 1/2)$ interior dip value $\frac{18 - 8\sqrt{2}}{7}$.
   - **Verdict:** **`unresolved`**.

3. **Theorem 5B2 — Complete 2-Parameter 3-Variable Cyclic Piecewise Envelope:**
   - **Prior art:** Shapiro, Nesbitt, Mordell, and Diananda on cyclic rational sums, and D. S. Mitrinović and P. M. Vasić (1970, *Analytic Inequalities*).
   - **Known boundary and special cases (`known`):** The boundary identity at $(a, b) = (1, 1)$ ($H_{1,1} \equiv 1$) and the special case $(a, b) = (2, 0)$ ($\sum_{\text{cyc}} \frac{x}{x + 2 y} \ge 1$) are **`known`**.
   - **Audit findings:** The full 2-parameter piecewise split of $H_{a, b}(x, y, z) = \sum_{\text{cyc}} \frac{x}{x + a y + b z}$ across $(a, b) \in \mathbb{R}_+^2$ at $a + b = 2$ was not retrieved verbatim in the 46 queries.
   - **Verdict:** **`known method, exact-form priority unresolved`** (with special cases $(1, 1)$ and $(2, 0)$ explicitly marked **`known`**).

4. **Family 5C (`5C1`–`5C3`) — Joint Compensating 2-Variable Symmetric Mean Bounds:**
   - **Prior art:** Gen-Di Wang, Chen-Yan Yang, and Yu-Ming Chu (`arXiv:1210.3875`), Hong-Hu Chu, Tie-Hong Zhao, and Yu-Ming Chu (2020, *Mathematica Slovaca*), Tie-Hong Zhao, Hong-Hu Chu, and Yu-Ming Chu (2022, *Journal of Mathematical Inequalities* / *JMI*), P. S. Bullen (2003, *Handbook of Means and Their Inequalities*), and Edward Neuman and József Sándor on sharp bivariate mean bounds.
   - **Known special cases and elementary reduction (`known`):** Theorem `5C2` at $p = 2$ ($C + A \ge 2 Q$) and Theorem `5C3` at $a = 1$ ($L_3 \ge C$) are **`known`**. Moreover, `5C3` follows identically for all real $a \le 1$ as the nonnegative linear combination $L_3 - [a C + (1-a)(2A - G)] = (L_3 - C) + (1-a)\frac{G(A-G)}{A} \ge 0$, so `5C3` receives **no separate discovery credit**.
   - **Verdict:** **`known method, exact-form priority unresolved`** for `5C1` and `5C2` (`5C2` at $p = 2$ **`known`**); **`known`** (elementary combination) for `5C3`.

### 6.2 Web-Index and Print-Monograph Coverage Caveat

Online search indices and preprint servers do not exhaustively cover print monographs, regional contest journals (such as *Gazeta Matematică-B*, *Crux Mathematicorum*, and *Kvant*), or non-OCR'd PDF compendia.
A zero-match result in a 68-query audit therefore supports at most an **`unresolved`** verdict and does not prove global priority.

---

## 7. M5.2 2-Variable `LocalIndex` and Three-Way Ablation on Suites 4, 5, and 6

*Status: `completed` (Milestone M5 Target 5.2 — 2-variable local-bound support in `LemmaBank::LocalIndex`, leak-free 1-variable and 2-variable archive export, direct `LocalIndex` activity telemetry, and equal-budget three-way ablation on Suites 4, 5, and 6).*

### 7.1 2-Variable `LocalIndex` Architecture and Leak-Free Export (`results/stage5/local_lemmas_v2.jsonl`)

1. **`LemmaBank::LocalIndex` extension ([lemma_bank.rs](../crates/prover/src/lemma_bank.rs)):**
   - Accepts independently `verify`-replayed 1-variable and 2-variable `Ge`/`Le` flat L0 lemmas (each assumption is a single variable sign `v > 0` or `v >= 0`; supports pure rational and `RadicalLift` certificates; excludes `homogenization` and `case_split`).
   - Generalizes `ShapeKey` to AC-normalized (`+`, `-`, `*`, constant `/`) 2-slot patterns (`VarSlot(0)`, `VarSlot(1)`), collects disjoint covering candidate slot pairs `(e_0, e_1)`, checks both variable sign guards via `CertBuilder`, alpha-renames `RadicalLift` variables while matching AC-reordered target radicands, and replays every composed `ProofCert` through `verify::verify_proof`.
   - Adds `coupled_denoms` to `ExprCost` so denominator-decoupling bounds such as `1/(x + a*y) <= (1/x + 1/(a*y))/4` strictly decrease cost without introducing rewrite cycles.
   - Retains post-`THEORIES` / pre-`Transform` scheduling and the bounded sub-solve cap $\min(\text{timeout}/5, 1200\text{ ms})$.
   - Exposes `local_attempts()`, `local_term_hits()`, `local_arity2_term_hits()`, `local_hits()`, `local_arity2_hits()`, and optional zero-overhead JSONL telemetry via `GENESIS_LEMMAS_STATS`.
2. **Integration tests ([lemma_bank_local.rs](../crates/prover/tests/lemma_bank_local.rs)):**
   - **8 / 8** tests pass in release mode (`0.71 s`), including 3-variable cyclic composition with 2-variable rational (`x^2/(x+y)`), denominator-decoupling (`1/(x+2*y)`), and `RadicalLift` (`sqrt(x^2-x*y+y^2)` with AC-reordered radicands and variable collision `"r"`) lemmas, plus negative tests rejecting missing or non-strict positivity guards on either variable.
3. **Leak-free archive export ([local_lemma_export.rs](../crates/discover/src/bin/local_lemma_export.rs)):**
   - Strictly zero references to `benchmarks/` (`grep -rn "benchmarks/" crates/discover/` returns 0 matches).
   - **Candidates evaluated:** 6,427 (17 1-variable families + 10 pure mathematical 2-variable families covering $\sqrt{x^2 + 2 a x y + y^2}$ linear, secant, and `[1/1]` Padé rational bounds for $a \in \{-1/2, 0, 1/2\}$, $\sqrt{x y}$, $1/\sqrt{x y}$, $x^2/(a x + b y)$, $x^p/y^{p-1}$, $(x^2+y^2)/(x+y)$, $(x^3+y^3)/(x^2+y^2)$, $x y/(a x + b y)$, $1/(a x + b y)$ rational decoupling and simplex tangents, and quadratic-denominator decoupling).
   - **Verified lemmas exported:** **2,122** (**2,022** 1-variable + **100** 2-variable) in **5.16 s** (32 threads) -> `results/stage5/local_lemmas_v2.jsonl`.
   - **`LemmaBank::load_files` reload:** **2,122 / 2,122** entries independently verified; **2,069** indexed `LocalIndex` orientations (**100** 2-variable orientations).
   - **Domain generality breakdown:** `any` = **180**, `nonneg` = **1,540**, `pos` = **402**; `RadicalLift` lemmas = **759**.

### 7.2 Equal-Budget Three-Way Ablation Results on Suites 4, 5, and 6

All nine runs executed sequentially on the same machine under equal configured timeout and thread budgets: `target/release/bench run`, `--threads 32`, `--timeout 15`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `RAYON_NUM_THREADS=32`.
Every generated solution archive was independently replayed offline through `target/release/bench replay` (**4,582 / 4,582** total replays, **0** false proofs).

| Suite (Items) | Arm | Configuration | Proved | Disproved | Unknown | P50 / P95 (lower order stat.) | Wall Time | Whole Hits | Local Attempts | Local Term Hits (2-var) | Local Proof Hits (2-var) | Offline Replay (False Proofs) |
|---|---|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---|
| **Suite 4** (800) | **Arm 1** | Baseline (`GENESIS_LEMMAS` unset) | 628 (78.5%) | 2 | 170 | 58 ms / 9,216 ms | 57.86 s | 0 | 0 | 0 (0) | 0 (0) | 630/630 (**0**) |
| **Suite 4** (800) | **Arm 2** | Whole-goal (`GENESIS_LEMMAS_LOCAL=0`) | 628 (78.5%) | 2 | 170 | 59 ms / 8,918 ms | 60.80 s | 0 | 0 | 0 (0) | 0 (0) | 630/630 (**0**) |
| **Suite 4** (800) | **Arm 3** | Whole-goal + `LocalIndex` (`LOCAL=1`) | 628 (78.5%) | 2 | 170 | 57 ms / 9,419 ms | 61.61 s | 0 | 0 | 0 (0) | 0 (0) | 630/630 (**0**) |
| **Suite 5** (800) | **Arm 1** | Baseline (`GENESIS_LEMMAS` unset) | 606 (75.8%) | 0 | 194 | 42 ms / 2,216 ms | 23.70 s | 0 | 0 | 0 (0) | 0 (0) | 606/606 (**0**) |
| **Suite 5** (800) | **Arm 2** | Whole-goal (`GENESIS_LEMMAS_LOCAL=0`) | 606 (75.8%) | 0 | 194 | 42 ms / 2,604 ms | 26.24 s | 1 | 0 | 0 (0) | 0 (0) | 606/606 (**0**) |
| **Suite 5** (800) | **Arm 3** | Whole-goal + `LocalIndex` (`LOCAL=1`) | 606 (75.8%) | 0 | 194 | 44 ms / 2,166 ms | 23.76 s | 1 | 12 | 37 (33) | 0 (0) | 606/606 (**0**) |
| **Suite 6** (550) | **Arm 1** | Baseline (`GENESIS_LEMMAS` unset) | 291 (52.9%) | 0 | 259 | 457 ms / 15,053 ms | 68.18 s | 0 | 0 | 0 (0) | 0 (0) | 291/291 (**0**) |
| **Suite 6** (550) | **Arm 2** | Whole-goal (`GENESIS_LEMMAS_LOCAL=0`) | 291 (52.9%) | 0 | 259 | 646 ms / 15,021 ms | 90.13 s | 0 | 0 | 0 (0) | 0 (0) | 291/291 (**0**) |
| **Suite 6** (550) | **Arm 3** | Whole-goal + `LocalIndex` (`LOCAL=1`) | 292 (53.1%) | 0 | 258 | 608 ms / 15,031 ms | 102.47 s | 0 | 38 | 95 (37) | 0 (0) | 292/292 (**0**) |

**Combined Suites 4, 5, and 6 totals (`2,150` items):**
- **Arm 1 (Baseline):** **1,527** decided (`1,525` `proved` + `2` `disproved`), total wall **149.74 s**.
- **Arm 2 (`GENESIS_LEMMAS_LOCAL=0`):** **1,527** decided (`1,525` `proved` + `2` `disproved`; net **0** vs Arm 1), total wall **177.17 s**, `whole_hits = 1`.
- **Arm 3 (`GENESIS_LEMMAS_LOCAL=1`):** **1,528** decided (`1,526` `proved` + `2` `disproved`; net **+1** vs Arm 1 & Arm 2), total wall **187.84 s**, `whole_hits = 1`, `local_attempts = 50`, `local_term_hits = 132` (**70** from 2-variable lemmas), **`local_hits = 0`**.

### 7.3 Paired Diffs and Honest Diagnosis

**Measured paired win/loss and step-count diffs:**
- **Suite 4 (`800` items):** Arm 3 vs Arm 1 = **+0/-0** (0 step diffs); Arm 3 vs Arm 2 = **+0/-0**; Arm 2 vs Arm 1 = **+0/-0**.
- **Suite 5 (`800` items):** Arm 3 vs Arm 1 = **+0/-0** (1 step diff: `res_bullen_2003_lehmer_2v` shortened from `17` to `9` L0 steps via whole-goal `LemmaBank` match in both Arm 2 and Arm 3); Arm 3 vs Arm 2 = **+0/-0** (0 step diffs).
- **Suite 6 (`550` items):** Arm 3 vs Arm 1 = **+1/-0**; Arm 3 vs Arm 2 = **+1/-0**; Arm 2 vs Arm 1 = **+0/-0**. The single flip is `567_neq_T98`: Arm 3 proved it in `14,738 ms` (`832` L0 steps), whereas Arm 1 (`15,059 ms`, `cert_steps: null`) and Arm 2 (`15,065 ms`, `cert_steps: null`) timed out before finishing.

**Honest conclusion (facts, diagnosis, and proposals):**
- **Facts:**
  1. All **4,582 / 4,582** offline replays across all 9 runs passed with **0 false proofs**.
  2. Direct telemetry confirms **zero recorded `local_hits`** across Suites 4, 5, and 6. The sole additional solve on Suite 6 (`567_neq_T98`, `14,738 ms` vs `15,059 ms`/`15,065 ms` timeouts) occurred near the `15,000 ms` timeout with no recorded local proof hit; it is consistent with timing variation, and a single run per configuration cannot establish its cause. There is **no demonstrated solve-rate gain** attributable to `LocalIndex` on Suites 4, 5, and 6.
  3. The 2-variable matcher actively fired on real benchmark targets: **50** total `local_attempts` and **132** `local_term_hits` (**70** from 2-variable lemmas: **33** on Suite 5 Radon-type sums $a_i^p / b_i^{p-1}$ and **37** on Suite 6 cyclic radical sums such as $\sum_{\text{cyc}}\sqrt{a^2 + a b + b^2}$ and rational decoupling sums).
  4. On Suite 6, Arm 2 (`LOCAL=0`) added `+21.95 s` wall time over Arm 1 (`90.13 s` vs `68.18 s`), and Arm 3 (`LOCAL=1`) added `+12.34 s` over Arm 2 (`102.47 s` vs `90.13 s`).
- **Diagnosis of why 50 matched attempts yielded 0 proof hits:**
  1. **Ratio-dependent global inequalities (Suite 5):** Termwise fixed-ratio tangents such as $a_i^p/b_i^{p-1} \ge p a_i - (p - 1) b_i$ are sharp only at $a_i = b_i$, whereas Radon-type right-hand sides $(\sum a_i)^p / (\sum b_i)^{p-1}$ stay tight across arbitrary positive ratios $a_i / b_i$; the reduced goals therefore fail asymmetric feasible probes.
  2. **Irrational symmetry constants (Suite 6):** Cyclic radical targets such as $\sum_{\text{cyc}}\sqrt{a^2 + a b + b^2} \ge \sqrt{4\sum a^2 + 5\sum a b}$ (Theorem 5A3 at $a = 1/2$) attain equality with irrational coefficient $\sqrt{3}$ at $(1,1,1)$, so every pure-rational 2-variable lower bound loses a positive gap at $(1,1,1)$ and is pruned by the symmetric-center probe check.
  3. **Post-`THEORIES` coverage (Suite 4):** `0` local attempts were recorded on Suite 4 (no activity log file was created because the logger opens lazily). Many solved Suite 4 items close in `THEORIES` or equality handlers (such as `minif2f_aime_1989_p8`, which bypasses `THEORIES`) before `try_prove_local` runs, and some unknowns expire before reaching local rewriting.
- **Proposals:**
  1. Support parametric-constant (weighted) local bounds such as weighted Cauchy/Hölder $x^p/y^{p-1} \ge \lambda^{p-1}(p x - (p-1)\lambda y)$ with $\lambda = \sum x_i / \sum y_i$, and radical-coefficient local bounds (lifting $\sqrt{2}, \sqrt{3}$ inside the lemma) for cyclic radical sums.
  2. Reduce Arm 2 whole-goal lookup overhead on non-matching polynomial problems by avoiding repeated `Poly::from_expr` construction when `LemmaBank::by_sig` has no matching arity/head bucket.

---

## 8. Reproduction Commands

### 8.1 Stage 5.1 Sharp Parametric Discovery and Mutations

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt -p discover -- --check
cargo clippy --offline -p discover --bin sharp_stage5 -- -D warnings
cargo run --release --offline -p discover --bin sharp_stage5
```

### 8.2 Stage 5.2 2-Variable `LocalIndex`, Export, and Three-Way Ablation

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt -p prover -p discover -- --check
cargo clippy --offline -p prover --all-targets -- -D warnings
cargo test --offline -p prover --test lemma_bank_local --release

# Leak-free 1-var + 2-var lemma archive export
cargo run --release --offline -p discover --bin local_lemma_export -- \
  --out results/stage5/local_lemmas_v2.jsonl --threads 32

# Build release bench and run equal-budget 3-way ablation on Suites 4, 5, 6
cargo build --release --offline -p bench
OUT=results/stage5/ablation_v2
mkdir -p "$OUT"
for arm in arm1 arm2 arm3; do
  for pair in "suite4:benchmarks/suite4_olympiad.jsonl" \
              "suite5:benchmarks/suite5_research.jsonl" \
              "suite6:benchmarks/suite6_lips.jsonl"; do
    suite="${pair%%:*}"; bench_file="${pair#*:}"
    if [ "$arm" = "arm1" ]; then
      env -u GENESIS_LEMMAS -u GENESIS_LEMMAS_LOCAL -u GENESIS_LEMMAS_STATS \
        target/release/bench run "$bench_file" --threads 32 --timeout 15 \
        --out "$OUT/${arm}_${suite}_scoreboard.md" \
        --traces "$OUT/${arm}_${suite}_traces.jsonl" \
        --solutions-dir "$OUT/${arm}_${suite}_sol"
    elif [ "$arm" = "arm2" ]; then
      GENESIS_LEMMAS=results/stage5/local_lemmas_v2.jsonl GENESIS_LEMMAS_LOCAL=0 \
        GENESIS_LEMMAS_STATS="$OUT/${arm}_${suite}_stats.jsonl" \
        target/release/bench run "$bench_file" --threads 32 --timeout 15 \
        --out "$OUT/${arm}_${suite}_scoreboard.md" \
        --traces "$OUT/${arm}_${suite}_traces.jsonl" \
        --solutions-dir "$OUT/${arm}_${suite}_sol"
    else
      GENESIS_LEMMAS=results/stage5/local_lemmas_v2.jsonl GENESIS_LEMMAS_LOCAL=1 \
        GENESIS_LEMMAS_STATS="$OUT/${arm}_${suite}_stats.jsonl" \
        target/release/bench run "$bench_file" --threads 32 --timeout 15 \
        --out "$OUT/${arm}_${suite}_scoreboard.md" \
        --traces "$OUT/${arm}_${suite}_traces.jsonl" \
        --solutions-dir "$OUT/${arm}_${suite}_sol"
    fi
  done
done

# Independent pure-Rust offline replay of all 9 solution archives (0 false proofs)
for arm in arm1 arm2 arm3; do
  target/release/bench replay "$OUT/${arm}_suite4_sol/suite4_olympiad_solution.jsonl.gz"
  target/release/bench replay "$OUT/${arm}_suite5_sol/suite5_research_solution.jsonl.gz"
  target/release/bench replay "$OUT/${arm}_suite6_sol/suite6_lips_solution.jsonl.gz"
done
```
