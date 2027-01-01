# Track A Stage 3 Sharp Parametric Inequality Discoveries

Report date: `2027-01-01`.
Scope: Milestone M3.1 Step 2 (Track A sharp parametric inequality discovery, pure-L0 certification, mutation testing, and literature audit).
Source binary: [sharp_discover.rs](../crates/discover/src/bin/sharp_discover.rs).
Trusted verifier: [sharp_param.rs](../crates/verify/src/sharp_param.rs) (`verify::sharp_param`, 100% pure Rust, zero C dependencies, zero floating-point accept/reject decisions).

This report separates verified facts, literature verdicts, and open work.
Every evidence level is strict and unmerged (`proved`, `disproved`, `known`, `unknown`).

---

## 1. Executive Summary

The binary [sharp_discover.rs](../crates/discover/src/bin/sharp_discover.rs) runs leak-free discovery scans (zero access to `benchmarks/`), synthesizes minimal L0 DAG certificates, replays every certificate through `verify::sharp_param::{verify_sharp_parametric, verify_piecewise_sharp}`, and executes perturbation mutations on every sharp constant and regime boundary.

**Measured verification results (`cargo run --release --offline -p discover --bin sharp_discover`, 32 threads):**

| Family | Theorem ID | Domain & Parameters | Sharpness Certification | Evidence Level | L0 Steps | Replay Time | Novelty Verdict |
|---|---|---|---|---|---:|---:|---|
| **Family A** | **A1** ($n=3, k=1, m=2$) | $\frac{1}{2} \le a < 2$, $2 < b \le 11$; $x,y,z>0$, $xyz=1$ | Dual: `Attained` at $(1,1,1)$ + `BoundaryLimit` ($q=1$) along $(1/t,1/t,t^2)$ | `proved` | 220 + 306 | 36.0 ms + 52.2 ms | **`unresolved`** (extends Cîrtoaje 1991 single-term boundary $a=n-1$; unindexed print PDFs preclude certainty) |
| **Family A** | **A2** ($n=3, k=1, m=3$) | $\frac{1}{2} \le a < 2$, $2 < b \le 17$; $x,y,z>0$, $xyz=1$ | Dual: `Attained` at $(1,1,1)$ + `BoundaryLimit` ($q=1$) along $(1/t,1/t,t^2)$ | `proved` | 221 + 306 | 17.2 ms + 23.0 ms | **`unresolved`** (mismatched-power $(1,3)$ compensation; print-archive caveat applies) |
| **Family A** | **A3** ($n=4, k=1, m=2$) | $1 \le a < 3$, $3 < b \le 14$; $x,y,z,w>0$, $xyzw=1$ | Dual: `Attained` at $(1,1,1,1)$ + `BoundaryLimit` ($q=1$) along $(1/t,1/t,1/t,t^3)$ | `proved` | 350 + 427 | 63.1 ms + 64.9 ms | **`unresolved`** (4-variable compensating threshold with 2-lift L0 proof; print-archive caveat applies) |
| **Family B** | **B1** (degree-4/4 envelope) | $0 < a \le \frac{1}{3}$, $b > 0$; $u \in [0, 1)$ | `ExhaustiveBinarySplit` at $b \ge a^2$ (`Attained` at $u=0$) vs $b < a^2$ (`Attained` at interior $u^*$) | `proved` | 17 + 115 (132) | 12.8 ms | **`known method, exact-form priority unresolved`** (Möbius pullback $w=u/(u+1)$ of Landau quartic $w^4-2aw^3+bw^2$) |
| **Family B** | **B2** (degree-3/1 envelope) | $b > 0$, $a > 2b^3$; $u \in [0, 1)$ | `ExhaustiveBinarySplit` at $a < 2(b+1)^3$ (`Attained`, `degree: 3` lift) vs $a \ge 2(b+1)^3$ (`BoundaryLimit`, $q=1$) | `proved` | 56 + 71 (127) | 3.5 ms | **`known method, exact-form priority unresolved`** (cubic-root shifted AM-GM core; low standalone priority) |
| **Family C** | **C1** (`[1/1]` Padé-radical) | $-1 < a < 1$; $x, y > 0$ | Dual: `Attained` at $(1,1)$ + `BoundaryLimit` ($q=2$) along $(1, t)$ | `proved` | 68 + 138 | 3.7 ms + 12.9 ms | **`known method, exact-form priority unresolved`** (parametric unification of $a=0, 1/2$ bivariate mean bounds) |
| **Family C** | **C2** (`[2/2]` Padé-radical) | $-1 < a < 1$; $x, y > 0$ | Dual: `Attained` at $(1,1)$ + `BoundaryLimit` ($q=2$) along $(1, t)$ | `proved` | 85 + 175 | 52.1 ms + 183.7 ms | **`known method, exact-form priority unresolved`** (unique `[2/2]` two-point Hermite–Padé approximant with orders $(3,2)$ at $(0,1)$) |

**Totals:**
- Families certified: **3** (`A`, `B`, `C`).
- Distinct parametric theorems: **7** (`A1`, `A2`, `A3`, `B1`, `B2`, `C1`, `C2`).
- Verified pure-L0 sharp certificates: **14** (10 single-regime certificates + 2 exhaustive binary-split piecewise theorems covering 4 regimes).
- Total L0 kernel steps replayed: **2,555** (0 false proofs).
- Perturbation mutations tested and rejected: **30 / 30** (100% rejected).
- Exact counterexample disproofs of tightened goals (`verify::verify_counterexample`): **14 / 14**.
- End-to-end wall time (discovery scan + verification + mutations): **1.46 s**.

---

## 2. Family A — Joint Compensating Negative-Power Product-Simplex Inequalities

### 2.1 Motivation and Mechanism

Let $x_1, \dots, x_n > 0$ satisfy $\prod_{i=1}^n x_i = 1$.
For a single negative-power rational term $\sum_{i=1}^n \frac{1}{a + x_i^{-k}} \le \frac{n}{a+1}$, clearing denominators produces a numerator whose elementary-symmetric excess $(e_{n-1}(x^k) - n)$ carries the coefficient $a^{n-2}(a - (n - 1))$.
Whenever $0 < a < n - 1$, this coefficient is strictly negative.
Along the boundary ray $(1/t, \dots, 1/t, t^{n-1})$ as $t \to 0^+$, the single sum converges to $\frac{n - 1}{a} > \frac{n}{a + 1}$, so the single-term bound fails globally.

A compensating regime pairs a failing term ($a < n - 1$, exponent $k$) with a stabilizing term ($b > n - 1$, higher exponent $m > k$):

$$\sum_{i=1}^n \left(\frac{1}{a + x_i^{-k}} + \frac{\lambda}{b + x_i^{-m}}\right) \le \frac{n}{a + 1} + \frac{n\lambda}{b + 1}.$$

Matching the boundary limit along $(1/t, \dots, 1/t, t^{n-1})$ as $t \to 0^+$ fixes the exact sharp compensation threshold:

$$\lambda^*(a, b; n) = \frac{(n - 1 - a)\, b (b + 1)}{(b - (n - 1))\, a (a + 1)}.$$

At $\lambda = \lambda^*(a, b; n)$, the right-hand side simplifies identically to $\frac{n(n - 1)(b - a)}{a(a + 1)(b - (n - 1))}$, and the leading bilinear excess term $(e_{n-1}(x^k) - n)(e_{n-1}(x^m) - n)$ cancels identically to zero.
Via the identity $\frac{1}{a + x_i^{-k}} = \frac{1}{a}\left(1 - \frac{1}{1 + a x_i^k}\right)$, the same inequality takes the equivalent positive-power form:

$$\sum_{i=1}^n \left(\frac{1}{1 + a x_i^k} + \frac{(n - 1 - a)(b + 1)}{(b - (n - 1))(a + 1)} \cdot \frac{1}{1 + b x_i^m}\right) \ge \frac{n(b - a)}{(a + 1)(b - (n - 1))}.$$

### 2.2 Discovery Scan Results

The parallel scan in [sharp_discover.rs](../crates/discover/src/bin/sharp_discover.rs) tests rectangular parameter grids in the compensating regime:
- **A1** ($n=3, k=1, m=2$, 35 grid pairs): 35/35 single-term failures, 35/35 joint passes at $\lambda^*$, 35/35 joint failures at $\lambda^* - 10^{-3}$.
- **A2** ($n=3, k=1, m=3$, 35 grid pairs): 35/35 single-term failures, 35/35 joint passes at $\lambda^*$, 35/35 joint failures at $\lambda^* - 10^{-3}$.
- **A3** ($n=4, k=1, m=2$, 25 grid pairs): 25/25 single-term failures, 25/25 joint passes at $\lambda^*$, 25/25 joint failures at $\lambda^* - 10^{-3}$.

### 2.3 Certified Theorems

**Theorem A1 ($n = 3, k = 1, m = 2$).**
For all $\frac{1}{2} \le a < 2$, $2 < b \le 11$, and $x, y, z > 0$ with $xyz = 1$:

$$\sum_{\text{cyc}} \frac{1}{a + x^{-1}} + \frac{(2 - a)b(b + 1)}{(b - 2)a(a + 1)} \sum_{\text{cyc}} \frac{1}{b + x^{-2}} \le \frac{6(b - a)}{a(a + 1)(b - 2)}.$$

- **Pure-L0 proof structure:** Introduces degree-3 radical lifts $r_x = x^{1/3}, r_y = y^{1/3}, r_z = z^{1/3}$ to prove $e_1 - 3 \ge 0$ and $e_2 - 3 \ge 0$. Uses pure SOS identities $3((E_2 - 3) - 2(e_2 - 3)) = \sum_{\text{cyc}} (xy - yz)^2 + (e_2 - 3)^2 \ge 0$ and $2((E_1 - 3) - (e_2 - 3)) = \sum_{\text{cyc}} (x - y)^2 \ge 0$. Certifies the parameter coefficient $2 c_V + c_U - c_v > 0$ via $4(a + 1)^3 - 27 a^2 = (2 - a)^2 (4a + 1)$ and the homogenized Bernstein decomposition $243 Q_1(b) = 6 q^4 + 123 p q^3 + 819 p^2 q^2 + 1779 p^3 q + 105 p^4 > 0$ with $p = b - 2 > 0$, $q = 11 - b \ge 0$.
- **Dual sharpness (`proved`):**
  1. `Attained` at $(x, y, z) = (1, 1, 1)$ (220 L0 steps, 36.0 ms).
  2. `BoundaryLimit` along $(x, y, z) = (1/t, 1/t, t^2)$ for $0 < t \le 1$ with $q = 1$ and $K(a, b) = \frac{2 b(a + 1)(b - 2) + 2 a(2 - a)(b + 1)}{a^2 (a + 1) b (b - 2)}$ (306 L0 steps, 52.2 ms). This simultaneously certifies that $\lambda^*(a, b)$ cannot be reduced.

**Theorem A2 ($n = 3, k = 1, m = 3$).**
For all $\frac{1}{2} \le a < 2$, $2 < b \le 17$, and $x, y, z > 0$ with $xyz = 1$ (written in equivalent cleared-parameter form by multiplying by $a(a + 1)(b - 2) > 0$ to stay within `PolyLimits::default()` degree 24):

$$a(a + 1)(b - 2)\sum_{\text{cyc}} \frac{1}{a + x^{-1}} + (2 - a)b(b + 1)\sum_{\text{cyc}} \frac{1}{b + x^{-3}} \le 6(b - a).$$

- **Pure-L0 proof structure:** Uses the exact 3-variable cubic power-mean SOS identity $9\sum p_i^3 - (\sum p_i)^3 = (\sum p_i)\sum_{\text{cyc}}(p_i - p_j)^2 + 3\sum_{\text{cyc}}(p_i + p_j)(p_i - p_j)^2 \ge 0$ to derive $(F_2 - 3) \ge 3(e_2 - 3)$, and certifies $3 c_V - c_v > 0$ on $b \in (2, 17]$ via $125 Q_2(b) = 8 q^3 + 144 p q^2 + 639 p^2 q + 3 p^3 > 0$ ($p = b - 2, q = 17 - b$).
- **Dual sharpness (`proved`):** `Attained` at $(1, 1, 1)$ (221 steps, 17.2 ms) and `BoundaryLimit` along $(1/t, 1/t, t^2)$ with $q = 1$ (306 steps, 23.0 ms).

**Theorem A3 ($n = 4, k = 1, m = 2$).**
For all $1 \le a < 3$, $3 < b \le 14$, and $x, y, z, w > 0$ with $xyzw = 1$:

$$a(a + 1)(b - 3)\sum_{i=1}^4 \frac{1}{a + x_i^{-1}} + (3 - a)b(b + 1)\sum_{i=1}^4 \frac{1}{b + x_i^{-2}} \le 12(b - a).$$

- **Pure-L0 proof structure:** Proves $e_1 \ge 4, e_2 \ge 6, e_3 \ge 4$ using only two degree-2 lifts $r_1 = \sqrt{xy}, r_2 = \sqrt{zw}$ (no quartic roots). Uses $4((E_3 - 4) - 2(e_3 - 4)) = \sum_{1 \le i < j \le 4} (t_i - t_j)^2 + (e_3 - 4)^2 \ge 0$ and certifies $2 c_{U_3} - c_{u_3} > 0$ via $27(a + 1)^4 - 256 a^3 = (a - 3)^2(27 a^2 + 14 a + 3)$ and the positive Bernstein expansion of $512 b^3 - 27(b + 1)^4$ on $[3, 14]$. All `14` summands (6 single-excess terms and `8` mixed bilinear terms) are non-negative.
- **Dual sharpness (`proved`):** `Attained` at $(1, 1, 1, 1)$ (350 steps, 63.1 ms) and `BoundaryLimit` along $(1/t, 1/t, 1/t, t^3)$ with $q = 1$ (427 steps, 64.9 ms).

---

## 3. Family B — Multi-Contact Piecewise-Algebraic Symmetric Envelopes

### 3.1 Certified Piecewise Theorems

Both theorems represent 2-variable symmetric forms via $u = \frac{(x - y)^2}{(x + y)^2} \in [0, 1)$ and are certified by `verify_piecewise_sharp` as `PiecewiseCoverage::ExhaustiveBinarySplit`.

**Theorem B1 (First-Order Maxwell Bitangent Jump, Degree-4 / Degree-4 Rational Envelope).**
Global parameter domain: $0 < a \le \frac{1}{3}$, $b > 0$.
State domain: $u \ge 0$, $u < 1$.
Define:

$$R_{a, b}(u) = \frac{u^2 \big((1 - 2a + b)u^2 + (2b - 2a)u + b\big)}{(u + 1)^4}.$$

Exact exhaustive binary split at `split_expr = b`, `split_threshold = a^2`:
1. **Regime 1 ($b \ge a^2$):**
   $$R_{a, b}(u) \ge 0, \qquad \text{attained at } u = 0.$$
   Universal bound uses $R_{a, b}(u) = \frac{u^2((u - a(u + 1))^2 + (b - a^2)(u + 1)^2)}{(u + 1)^4} \ge 0$ (17 L0 steps).
2. **Regime 2 ($0 < b < a^2$):**
   $$R_{a, b}(u) \ge -\frac{27 a^4 - 36 a^2 b + 8 b^2 + (9 a^3 - 8 a b)\sqrt{9 a^2 - 8 b}}{32},$$
   attained at the interior double-root contact
   $$u^*(a, b) = \frac{3a + \sqrt{9a^2 - 8b}}{4 - 3a - \sqrt{9a^2 - 8b}} \in (0, 1).$$
   Universal bound uses the two-term SOS double-root factorization $8 \cdot 32(R_{\text{num}} - C(u + 1)^4) = (4u - (3a + s)(u + 1))^2\big((4u + (s - a)(u + 1))^2 + 4a(s - a)(u + 1)^2\big) \ge 0$ with $s = \sqrt{9a^2 - 8b} > a$ proved via `NonNegSquareDiff` (115 L0 steps).

- **Phase-transition behavior and Möbius reduction:** The Möbius bijection $w = \frac{u}{u + 1}$ maps $u \in [0, 1)$ onto $w \in [0, \frac{1}{2})$ and transforms $R_{a, b}(u)$ identically into the classical Landau double-well quartic $w^4 - 2 a w^3 + b w^2 = w^2\big((w - a)^2 + (b - a^2)\big)$. At the Maxwell point $b = a^2$, both $u = 0$ ($w = 0$) and $u^* = \frac{a}{1 - a} > 0$ ($w^* = a$) achieve the exact value $0$. As $b$ decreases past $a^2$, the global minimizer jumps discontinuously from $u = 0$ to the exact limiting value $u^*(a, a^{2-}) = \frac{a}{1 - a}$ (equal to $1/3$ at $a = 1/4$). On the finite-offset numerical grid at $a = 1/4$ ($b = a^2 \pm 0.002$, 2,001 grid points), the measured argmin displacement is $\Delta u = 0.3468$. Total replay: **132 L0 steps**, **12.8 ms**.

**Theorem B2 (Cubic-Root Interior Contact vs. Boundary Limit, Degree-3 / Degree-1 Rational Envelope).**
Global parameter domain: $b > 0$, $a > 2 b^3$.
State domain: $u \ge 0$, $u < 1$.
Define:

$$H_{a, b}(u) = \frac{u^3 + 3 b u^2 + 3 b^2 u + b^3 + a}{u + b}.$$

Exact exhaustive binary split at `split_expr = a`, `split_threshold = 2*(b + 1)^3`:
1. **Regime 1 ($2 b^3 < a < 2(b + 1)^3$):**
   $$H_{a, b}(u) \ge 3\left(\frac{a}{2}\right)^{2/3}, \qquad \text{attained at } u^*(a, b) = \left(\frac{a}{2}\right)^{1/3} - b \in (0, 1).$$
   Uses a `degree: 3` `RadicalLift` ($r^3 = a/2$), cubic `NonNegSquareDiff` ($k = 3$) for feasibility $0 \le u^* < 1$, and the cubic double-root factorization $(u + b - r)^2(u + b + 2r) \ge 0$ (56 L0 steps).
2. **Regime 2 ($a \ge 2(b + 1)^3$):**
   $$H_{a, b}(u) \ge \frac{(1 + b)^3 + a}{1 + b},$$
   unattained on $[0, 1)$ and certified via `BoundaryLimit` along $u = 1 - t$ ($0 < t \le 1$, $q = 1$, $K(a, b) = \frac{a}{b(1 + b)}$) (71 L0 steps).

Total replay: **127 L0 steps**, **3.5 ms**.

---

## 4. Family C — Multi-Contact Two-Point Padé-Radical Stability Bounds

Let $x, y > 0$, $-1 < a < 1$, $s = x + y$, $d = x - y$, and $c = \sqrt{\frac{1 + a}{2}} \in (0, 1)$.
Because $u \mapsto \sqrt{c^2 + (1 - c^2)u}$ is strictly concave on $[0, 1)$, Jensen's inequality yields only the linear secant chord $c s + (1 - c) d^2 / s$, which has order-1 contact at $x = y$ and order-1 contact at $y/x \to 0^+$.
The discovery scan in [sharp_discover.rs](../crates/discover/src/bin/sharp_discover.rs) evaluates 19 parameter values ($a \in \{-0.9, -0.8, \dots, 0.9\}$) and 99 interior points ($u \in \{0.01, \dots, 0.99\}$).
On that discrete grid (`numeric` screening evidence only; it does not by itself establish universal dominance or global worst-case error), `C1 > Jensen` and `C2 > C1` hold at all 1,881 grid points, and the maximum sampled relative error drops from $9.94 \times 10^{-2}$ (C1) to $1.26 \times 10^{-2}$ (C2).
Universal validity and sharpness of C1 and C2 across all $-1 < a < 1$ and $x, y > 0$ are proved separately by the pure-L0 certificates below.

**Theorem C1 (`[1/1]` Three-Contact Padé-Radical Lower Bound: Order-1 Center + Order-2 Boundary).**
For all $-1 < a < 1$ and $x, y > 0$:

$$\sqrt{x^2 + 2 a x y + y^2} \ge c s + \frac{2(1 - c) d^2 s}{(1 + c) s^2 + (1 - c) d^2}.$$

- **Pure-L0 proof structure:** Lifts $c = \sqrt{(1 + a)/2}$ and $r = \sqrt{x^2 + 2axy + y^2}$ via `RadicalLift`, proves $1 - c > 0$ via `NonNegSquareDiff`, and closes the universal bound by `NonNegSquareDiff` from the exact identity:
  $$r^2 \cdot \big((1 + c) s^2 + (1 - c) d^2\big)^2 - \text{num}_1^2 = 16 (1 - c)^3 (1 + c)\, x^2 y^2 (x - y)^2 \ge 0.$$
- **Dual sharpness (`proved`):**
  1. `Attained` at $(x, y) = (1, 1)$ (68 L0 steps, 3.7 ms).
  2. `BoundaryLimit` along $(x, y) = (1, t)$ ($0 < t \le 1$) with **quadratic squeeze rate $q = 2$** and pure-rational rate constant $K(a) = \frac{16}{1 + a}$ (138 L0 steps, 12.9 ms).

**Theorem C2 (`[2/2]` Five-Contact Hermite–Padé Radical Lower Bound: Order-3 Center + Order-2 Boundary).**
For all $-1 < a < 1$ and $x, y > 0$:

$$\sqrt{x^2 + 2 a x y + y^2} \ge c s + \frac{(1 - a)\, d^2 s \big(c s^2 + (1 - c) d^2\big)}{2(1 + a) s^4 + (1 - c)(5c + 1) d^2 s^2 + (1 - c)^2 d^4}.$$

- **Pure-L0 proof structure:** Uses the exact single-square remainder identity modulo $2c^2 = 1 + a$:
  $$r^2 \cdot \text{den}_2^2 - \text{num}_2^2 = 16 (1 - c)^5 (1 + c) \big(x y (x - y)^3\big)^2 \ge 0,$$
  closed via `NonNegSquareDiff`. The gap vanishes to 6th order in $(x - y)$ at equality ($O((x - y)^6)$) and to 2nd order at the boundary ($O((y/x)^2)$).
- **Dual sharpness (`proved`):**
  1. `Attained` at $(x, y) = (1, 1)$ (85 L0 steps, 52.1 ms).
  2. `BoundaryLimit` along $(x, y) = (1, t)$ ($0 < t \le 1$) with **quadratic squeeze rate $q = 2$** and pure-rational rate constant $K(a) = \frac{4}{(1 + a)^3}$ (175 L0 steps, 183.7 ms).

---

## 5. Mutation Testing and Counterexample Verification

Every theorem and every regime was subjected to two perturbations of magnitude $\pm 1/1000$:
1. **Loosened mutation:** Relax the sharp constant by $1/1000$, supply a valid pure-L0 universal `bound_cert` for the relaxed inequality, and verify that `verify_sharp_parametric` rejects the sharpness certificate (`EqualityProofFailed` for `Attained`, `SqueezeProofFailed` for `BoundaryLimit`).
2. **Tightened mutation:** Tighten the sharp constant by $1/1000$ (and for A1 BoundaryLimit, tighten the threshold $\lambda^* \mapsto \lambda^* - 1/1000$), verify that `verify_sharp_parametric` rejects with `BoundProofFailed`, and independently disprove the tightened goal using `verify::verify_counterexample` (exact rational / 128-bit rational-interval arithmetic).
3. **Piecewise coverage gap mutations:** Replace `>=` by `>` on the split boundary of B1 ($b = a^2$) and B2 ($a = 2(b + 1)^3$) and verify `verify_piecewise_sharp` rejects with `RegimeCoverageGap`.

| Test Target | Loosened Bound Rejected | Tightened Bound Rejected | Exact Counterexample Verified |
|---|---|---|---|
| A1 (`Attained`, RHS $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,b,x,y,z)=(1,3,1,1,1)$ |
| A1 (`BoundaryLimit` & $\lambda^* - 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1,3,10^5,10^5,10^{-10})$ |
| A2 (`Attained`, RHS $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1,3,1,1,1)$ |
| A2 (`BoundaryLimit`, RHS $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1,3,10^4,10^4,10^{-8})$ |
| A3 (`Attained`, RHS $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(2,4,1,1,1,1)$ |
| A3 (`BoundaryLimit`, RHS $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(2,4,10^4,10^4,10^4,10^{-12})$ |
| B1 Regime 1 ($b \ge a^2$, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,b,u)=(1/4, 1/8, 0)$ |
| B1 Regime 2 ($b < a^2$, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(1/3, 1/18, 774/1000)$ |
| B2 Regime 1 (cubic root, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,b,u)=(2, 1/2, 1/2)$ |
| B2 Regime 2 (`BoundaryLimit`, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(20, 1, 99999/100000)$ |
| C1 `[1/1]` (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(a,x,y)=(0,1,1)$ |
| C1 `[1/1]` (`BoundaryLimit` $q=2$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(0, 1, 1/1000)$ |
| C2 `[2/2]` (`Attained`, $\pm 1/1000$) | Yes (`EqualityProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(0,1,1)$ |
| C2 `[2/2]` (`BoundaryLimit` $q=2$, $\pm 1/1000$) | Yes (`SqueezeProofFailed`) | Yes (`BoundProofFailed`) | Yes at $(0, 1, 1/1000)$ |
| B1 & B2 coverage-gap mutations | — | Yes (`RegimeCoverageGap`, 2/2) | N/A |

**Result:** **30 / 30** mutations rejected, **14 / 14** tightened statements formally disproved (`disproved`), **0** false proofs.

---

## 6. Strict Literature Audit (`2027-01-01`)

This section records **14 verbatim queries** from the `sharp_discover` session (Section 6.1) plus a summary of an independent **40-query `Gemini Helium (High)`** strict prior-art audit executed on `2027-01-01` (Section 6.3).
Only the 14 queries in Section 6.1 are listed verbatim in this document.

### 6.1 Initial Discovery Queries (14 Queries)

| # | Date | Query | Primary Sources / Domains Returned |
|---|---|---|---|
| Q1 | `2027-01-01` | `"1/(a + x)" "xyz = 1" Cîrtoaje inequality product simplex` | `upg-ploiesti.ro`, `cut-the-knot.org`, `mathproblems-ks.org`, `recreatiimatematice.ro` |
| Q2 | `2027-01-01` | `"1/(a + 1/x)" OR "x/(a*x + 1)" "xyz = 1" compensating sum two terms inequality` | `scribd.com` (Olympiad $xyz=1$ rational sum collections) |
| Q3 | `2027-01-01` | `"Vasile Cîrtoaje" "1/(a + x)" OR "1/(k + x)" "abc = 1" sharp inequality` | `upg-ploiesti.ro`, `cut-the-knot.org`, `dokumen.pub` |
| Q4 | `2027-01-01` | `"Vasile Cirtoaje" "1/(1 + a)" OR "1/(k + a)" "product" "equal variables" JIPAM OR MIA` | `mathineq.org` (JIPAM Vol. 8, Issue 1, Art. 15, 2007), `upg-ploiesti.ro`, `researchgate.net` |
| Q5 | `2027-01-01` | `"Cirtoaje" "x_1 x_2" "1/(a + x_i)" OR "1/(k + x_i)" "n - 1" inequality` | `cut-the-knot.org`, `mathoverflow.net`, `stackexchange.com` |
| Q6 | `2027-01-01` | `"Pham Kim Hung" "Secrets in Inequalities" "abc = 1" "1/(a + x)" OR "x/(ax+1)"` | `wordpress.com` (*Secrets in Inequalities*, Vols. 1–2) |
| Q7 | `2027-01-01` | `site:artofproblemsolving.com "xyz = 1" "1/(a + x^2)" OR "1/(a + 1/x)" sum inequality` | No exact AoPS match for compensating two-term mismatched-power sum |
| Q8 | `2027-01-01` | `"Mitrinovic" OR "Hardy Littlewood Polya" piecewise sharp rational envelope double root phase transition inequality` | `kg.ac.rs`, `mathdoc.fr`, `arxiv.org`, `inria.fr` |
| Q9 | `2027-01-01` | `"sqrt(x^2 + 2*a*x*y + y^2)" OR "sqrt(x^2 + 2axy + y^2)" rational Padé sharp bound Yang Chu Tian` | No direct match for full parametric $a \in (-1,1)$ |
| Q10 | `2027-01-01` | `"Yang" "Chu" "Tian" Padé approximant bivariate mean sharp rational bound quadratic mean` | `arxiv.org`, `aimspress.com`, `scispace.com`, `wikipedia.org` |
| Q11 | `2027-01-01` | `"two-point Padé" OR "Hermite-Padé" "sqrt(1 + x)" OR "sqrt(x^2 + y^2)" sharp inequality rational bound` | `mdpi.com`, `mathoverflow.net`, `researchgate.net`, `bas.bg` |
| Q12 | `2027-01-01` | `"Zhen-Hang Yang" "Yu-Ming Chu" sharp rational bounds "contraharmonic" OR "quadratic mean" OR "Heronian"` | `arxiv.org`, `ele-math.com`, `scik.org`, `mathnet.ru` |
| Q13 | `2027-01-01` | `"sqrt(a^2 + ab + b^2)" OR "sqrt(x^2 + xy + y^2)" sharp rational lower bound inequality` | Classical linear/Euclidean bounds ($\frac{\sqrt{3}}{2}(x+y)$, $\max(x,y)$) |
| Q14 | `2027-01-01` | `site:arxiv.org "sharp rational" "sqrt" "Padé" OR "bivariate mean" "x - y" "x + y"` | No exact arXiv match for parametric `[2/2]` 5-contact radical lower bound |

### 6.2 Family-by-Family Prior Art Mapping and Strict Verdicts

1. **Family A (`A1`, `A2`, `A3`) — Joint Compensating Negative-Power Product-Simplex Inequalities:**
   - **Closest prior art:** Vasile Cîrtoaje (1991, *Gazeta Matematică-B*) for the single-term boundary case $a = n - 1$ ($\sum_{i=1}^n \frac{1}{1 + (n - 1)x_i} \ge 1$, equivalently $\sum_{i=1}^n \frac{1}{n - 1 + x_i^{-1}} \le 1$); Vasile Cîrtoaje (2007, *"The Equal Variable Method"*, *JIPAM* Vol. 8, Issue 1, Art. 15; *Algebraic Inequalities — Old and New Methods*, 2006); Vasile Cîrtoaje, A. Baiesu, and M. Popescu (2023, *Mathematical Inequalities & Applications* / *MIA*); and Pham Kim Hung (*Secrets in Inequalities*, Vols. 1–2).
   - **Equivalent form and exact difference:** Using $\frac{1}{a + x_i^{-k}} = \frac{1}{a}(1 - \frac{1}{1 + a x_i^k})$, Theorems A1–A3 are algebraically equivalent to the positive-power compensating sum:
     $$\sum_{i=1}^n \left(\frac{1}{1 + a x_i^k} + \frac{(n - 1 - a)(b + 1)}{(b - (n - 1))(a + 1)} \cdot \frac{1}{1 + b x_i^m}\right) \ge \frac{n(b - a)}{(a + 1)(b - (n - 1))}.$$
     Single-term bounds fail globally whenever $a < n - 1$. Theorems A1–A3 operate strictly in $a < n - 1 < b$ with mismatched exponents $(k, m) \in \{(1, 2), (1, 3)\}$, cancel the leading bilinear excess term at $\lambda^*(a, b; n)$, and provide pure-L0 SOS proofs with dual `Attained` + `BoundaryLimit` certificates.
   - **Verdict:** **`unresolved`**. No direct published match was found in the 14 verbatim `sharp_discover` queries or the 40-query `Gemini Helium (High)` audit summary. Unindexed print PDFs (Romanian contest journals, *Crux Mathematicorum*, and offline problem compendia) prevent claiming certainty of priority.

2. **Family B (`B1`, `B2`) — Multi-Contact Piecewise-Algebraic Symmetric Envelopes:**
   - **Closest prior art:** Classical discriminant/bitangent envelope theory (Mitrinović, *Analytic Inequalities*; Hardy–Littlewood–Pólya, *Inequalities*; Landau-type double-well quartics $w^4 - 2aw^3 + bw^2$); AM-GM cubic minimization $t^2 + a/t \ge 3(a/2)^{2/3}$; and the repository's quadratic regression example `(u^2 + a)/(u + b)` in [sharp_param.rs](../crates/verify/src/sharp_param.rs).
   - **Exact algebraic reduction:**
     - **B1** is obtained from the classical quartic double-well $w^4 - 2 a w^3 + b w^2 = w^2((w - a)^2 + (b - a^2))$ (with Maxwell bitangent point $b = a^2$) by the Möbius bijection $w = \frac{u}{u + 1}$ mapping $u \in [0, 1)$ onto $w \in [0, \frac{1}{2})$. The piecewise sharp formulation and two-term pure-L0 SOS certificate formalize this transition on $[0, 1)$, but the underlying algebraic mechanism is classical.
     - **B2** reduces to the shifted AM-GM cubic $(u + b)^2 + a/(u + b)$ after dividing out $(u + b)^2$. It exercises `degree: 3` `RadicalLift` and cubic `NonNegSquareDiff` in `verify_piecewise_sharp` with no standalone priority claim.
   - **Verdict:** **`known method, exact-form priority unresolved`** for both **B1** and **B2**.

3. **Family C (`C1`, `C2`) — Multi-Contact Two-Point Padé-Radical Stability Bounds:**
   - **Closest prior art:** George A. Baker Jr. and Peter Graves-Morris (*Padé Approximants*, two-point Hermite–Padé and Stieltjes-function rational bounds); Miao-Kun Wang, Zhen-Hang Yang, and Yu-Ming Chu (2012); Wei-Dong Jiang and Feng Qi (2014/2015); Zhen-Hang Yang, Yu-Ming Chu, and Jing-Feng Tian (2014–2024); and Tie-Hong Zhao and Yu-Ming Chu (2023) on sharp rational bounds for bivariate means (root-mean-square / quadratic mean, Heronian mean, and weighted power means).
   - **Exact characterization and parameter mappings:**
     - **C2** is the unique `[2/2]` two-point Hermite–Padé approximant to $\sqrt{c^2 + (1 - c^2)u}$ matching contact orders $(3, 2)$ at $(u = 0, u = 1)$ (giving $O((x - y)^6)$ center error and $O((y/x)^2)$ boundary error, with exact single-square remainder $16(1 - c)^5(1 + c)(xy(x - y)^3)^2$).
     - Specializing $a = -\frac{1}{2}$ yields $c = \frac{1}{2} \in \mathbb{Q}$, giving a purely rational `[2/2]` lower bound for $\sqrt{x^2 - xy + y^2}$.
     - Specializing $a = 0$ ($c = 1/\sqrt{2}$) recovers sharp `[1/1]` and `[2/2]` rational bounds for the root-mean-square (RMS) radical $\sqrt{x^2 + y^2} = \sqrt{2}\,Q(x, y)$; specializing $a = \frac{1}{2}$ ($c = \sqrt{3}/2$) recovers bounds for $\sqrt{x^2 + xy + y^2}$.
     - **C1** is the lower-order `[1/1]` two-point Padé lower bound with contact orders $(1, 2)$ at $(0, 1)$, unifying the $a = 0$ and $a = 1/2$ bivariate mean bounds over all $a \in (-1, 1)$.
   - **Verdict:** **`known method, exact-form priority unresolved`** for both **C1** and **C2** (the two-point Hermite–Padé construction of Baker & Graves-Morris determines C2 uniquely, though no exact published closed form covering all $a \in (-1, 1)$ was located in the audited papers).

### 6.3 Independent 40-Query Strict Prior-Art Audit (`Gemini Helium (High)`, `2027-01-01`)

An independent 40-query literature audit was executed by `Gemini Helium (High)` on `2027-01-01` to stress-test all three families against classical olympiad archives, monograph references, and bivariate-mean inequality journals (summarized below; the 40 query strings are not individually tabulated in this document).

- **Key additional references identified:**
  1. **Family A:** Vasile Cîrtoaje (1991, *Gazeta Matematică-B*) for the foundational single-term boundary inequality at $a = n - 1$; Vasile Cîrtoaje (2007, *JIPAM* Vol. 8, Issue 1, Art. 15) on the Equal Variable Method; and Vasile Cîrtoaje, A. Baiesu, and M. Popescu (2023, *MIA*) on generalized symmetric rational product-simplex sums.
  2. **Family B:** Classical quartic double-well / Maxwell bitangent analysis under the Möbius map $w = u/(u + 1)$, confirming that B1 is an exact rational pullback of $w^2((w - a)^2 + (b - a^2))$ and does not merit an unqualified novelty label.
  3. **Family C:** George A. Baker Jr. and Peter Graves-Morris (*Padé Approximants*) for two-point Hermite–Padé theory of Stieltjes functions; Miao-Kun Wang, Zhen-Hang Yang, and Yu-Ming Chu (2012), Wei-Dong Jiang and Feng Qi (2014/2015), and Tie-Hong Zhao and Yu-Ming Chu (2023) on sharp rational and Padé-type bounds for RMS, Heronian, and bivariate means.
- **Consolidated verdict downgrades:** All unqualified `"Novel"` labels were removed. Family A (`A1`, `A2`, `A3`) is classified as **`unresolved`**; Family B (`B1`, `B2`) and Family C (`C1`, `C2`) are classified as **`known method, exact-form priority unresolved`**.
- **Print-archive limitation caveat:** Web search and arXiv queries do not exhaustively index legacy print journals (for example, *Gazeta Matematică-B*, *Crux Mathematicorum*, *Kvant*, and regional Romanian or Eastern European olympiad compendia) or non-OCR'd PDF books. A negative search result therefore establishes at most `unresolved` status, never absolute priority.

---

## 7. M3.2 Three-Way Paired Ablation on Suites 4 & 6

*Status: `completed` (Milestone M3.2 Step 2 v2 — multi-center leak-free 1-variable local-lemma archive, post-`THEORIES` scheduling with symmetric-center pre-filtering and capped sub-solve timeout, and three-way paired ablation under equal configured timeout and thread budgets).*

### 7.1 Leak-Free Multi-Center Local-Lemma Archive (`results/stage3/local_lemmas.jsonl`)

The binary [local_lemma_export.rs](../crates/discover/src/bin/local_lemma_export.rs) synthesizes 1-variable rational and radical local bounds at standard simplex centers $x_0 \in \{1, 1/2, 1/3, 1/4\}$ with zero references to `benchmarks/` (`grep -rn "benchmarks/" crates/discover/` returns 0 matches).
Every exported lemma carries a flat pure-L0 certificate (no `case_split`, no `homogenization`) that passes `verify::verify_proof`, `verify::logic::Certificate::check`, `discover::evidence::Record::checked`, and reload via `prover::lemma_bank::LemmaBank::load_files`.

- **Candidates evaluated:** 6,327 (17 pure mathematical families covering $x^p/(a x^q + b)$, $1/(a x + b)^k$, $1/(a x^q + b)$, $1/x^k$, $(x^p + a)/(b x + c)$, $(x^p + a)/(x^q + b)$, $\sqrt{a x + b}$, $1/\sqrt{a x + b}$, $x/\sqrt{a x^2 + b}$, $x/\sqrt{a x + b}$, and $\sqrt{x}/(x + a)$).
- **Verified lemmas exported:** **2,022** in **3.59 s** (32 threads; expanded from 471 in v1).
- **`LemmaBank::load_files` reload:** **2,022 / 2,022** entries verified; **1,969** indexed `LocalIndex` orientations.
- **Domain generality breakdown:** `any` (unconstrained) = **180**, `nonneg` (`x >= 0`) = **1,528**, `pos` (`x > 0`) = **314**; `RadicalLift` lemmas = **733**.
- **Center breakdown:** $x_0 = 1$ (**808**: 700 tangent/power + 66 AM-GM + 42 linear reciprocal), $x_0 = 1/2$ (**411**: 381 + 25 + 5), $x_0 = 1/3$ (**367**: 348 + 17 + 2), $x_0 = 1/4$ (**408**: 374 + 30 + 4), `global` (**20**), $x_0 = 0$ (**8**).

### 7.2 Scheduling, Pre-Filter, and Timeout Controls

Three targeted fixes were applied before re-running the ablation:
1. **Post-`THEORIES` scheduling ([search.rs](../crates/prover/src/search.rs)):** `try_prove_local` now executes immediately after `THEORIES` and immediately before `Action::Transform`, and `DeadlineGuard::enter_duration` enables sub-second cooperative caps.
2. **Symmetric-center ranking and exact probe pre-filter ([lemma_bank.rs](../crates/prover/src/lemma_bank.rs)):** `infer_symmetric_center` infers $c > 0$ in $O(|\text{assumptions}|)$ from `Eq` assumptions (for example $a + b + c = 1 \mapsto 1/3$, $a + b + c + d = 1 \mapsto 1/4$, $a b c = 1 \mapsto 1$; default $1$). Candidate bounds per term are ranked by exact `BigRational` / 64-bit interval gap at $(c, \dots, c)$, classifying a match as exactly tight only when both interval endpoints equal zero (`lo == 0 && hi == 0`). Any reduced candidate goal evaluating $< 0$ at $(c, \dots, c)$ or up to 2 feasible asymmetric rational probes is rejected before `strategy.solve`.
3. **Bounded sub-solve budget ([lemma_bank.rs](../crates/prover/src/lemma_bank.rs)):** Each reduced sub-solve is capped to $\min(\text{timeout}/5, 1200\text{ ms})$ (at least $100\text{ ms}$ when `timeout > 0`, never exceeding the remaining parent deadline), with at most 2 candidate sub-solves per problem.

### 7.3 Three-Way Ablation Results Under Equal Configured Timeout and Thread Budgets (v2)

All three arms ran sequentially on the same machine under equal configured timeout and thread budgets: `target/release/bench run`, `--threads 32`, `--timeout 15`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `RAYON_NUM_THREADS=32` (wall-clock / thread-budget parity, not proven equal total CPU-seconds).
Arm 2 isolates whole-goal `LemmaBank` matching by setting `GENESIS_LEMMAS_LOCAL=0`.
Every generated solution archive was replayed offline through `target/release/bench replay` (`verify` kernel; **2,766 / 2,766** total replays, **0** false proofs).

| Arm | Configuration | Suite 4 Proved (800) | Suite 4 Disproved | Suite 4 Unknown | Suite 4 P50 / P95 | Suite 4 Wall | Suite 6 Proved (550) | Suite 6 Disproved | Suite 6 Unknown | Suite 6 P50 / P95 | Suite 6 Wall | Offline Replay (False Proofs) |
|---|---|---:|---:|---:|---|---:|---:|---:|---:|---|---:|---|
| **Arm 1** | Baseline (`GENESIS_LEMMAS` unset) | 629 (78.6%) | 2 | 169 | 48 ms / 9,203 ms | 56.31 s | 292 (53.1%) | 0 | 258 | 442 ms / 15,010 ms | 64.24 s | 631/631 & 292/292 (**0**) |
| **Arm 2** | Whole-goal `LemmaBank` (`GENESIS_LEMMAS_LOCAL=0`) | 628 (78.5%) | 2 | 170 | 52 ms / 8,960 ms | 57.50 s | 291 (52.9%) | 0 | 259 | 530 ms / 15,054 ms | 71.85 s | 630/630 & 291/291 (**0**) |
| **Arm 3** | Whole-goal + `LocalIndex` (`GENESIS_LEMMAS_LOCAL=1`) | 628 (78.5%) | 2 | 170 | 50 ms / 8,977 ms | 63.27 s | 292 (53.1%) | 0 | 258 | 592 ms / 15,126 ms | 68.59 s | 630/630 & 292/292 (**0**) |

**Combined Suites 4 & 6 totals (`1,350` items):**
- **Arm 1 (Baseline):** **923** decided (`631 + 292`: `921` `proved` + `2` `disproved`).
- **Arm 2 (Whole-goal `LemmaBank`):** **921** decided (`630 + 291`: `919` `proved` + `2` `disproved`; **-2** vs Baseline).
- **Arm 3 (Whole-goal + `LocalIndex`):** **922** decided (`630 + 292`: `920` `proved` + `2` `disproved`; **-1** vs Baseline, **+1** vs Arm 2).
- **Bottom line:** There is **no demonstrated net solve-rate gain vs baseline** from 1-variable local rewriting on Suites 4 & 6.

### 7.4 Paired Diffs, Regression Elimination, and Honest Diagnosis

**Measured paired win/loss counts (v2):**
- **Suite 4 (`800` items):**
  - Arm 3 vs Arm 1: **+0** wins, **-1** loss (net **-1**): `imo_steps_imo_1983_p6_lemmas_imo_1983_p6_5_1` (`15,506 ms` timeout vs `12,522 ms` in Arm 1; same item timed out in Arm 2 at `15,290 ms`).
  - Arm 3 vs Arm 2: **+0** wins, **-0** losses (net **0**).
  - Arm 2 vs Arm 1: **+0** wins, **-1** loss (net **-1**, `imo_steps_imo_1983_p6_lemmas_imo_1983_p6_5_1`).
- **Suite 6 (`550` items):**
  - Arm 3 vs Arm 1: **+0** wins, **-0** losses (net **0**).
  - Arm 3 vs Arm 2: **+1** win (`567_neq_T98`, `13,974 ms` vs `15,389 ms`), **-0** losses (net **+1**).
  - Arm 2 vs Arm 1: **+0** wins, **-1** loss (`567_neq_T98`, `15,389 ms` vs `13,971 ms`).

**Budget-starvation regressions eliminated (v1 pre-`THEORIES` vs v2 post-`THEORIES`):**
- `567_pdf_P312` (Suite 6): recovered from `15,086 ms` timeout loss (v1) to **`54 ms` proved** (Arm 1: `57 ms`, Arm 2: `57 ms`, Arm 3: `54 ms`, 79 L0 steps).
- `nat_china_cmo_2005_p1` (Suite 4): recovered from `13,013 ms` slowdown (v1) to **`1,617 ms`** (Arm 1: `1,657 ms`, Arm 2: `1,665 ms`, 1,105 L0 steps).
- Suite 6 Arm 3 wall time: reduced from **98.47 s** (v1) to **68.59 s** (v2, **-29.88 s / -30.3%**).

**Certificate comparison (v1 pre-`THEORIES` vs v2 post-`THEORIES`):**
In v2 (post-`THEORIES`), **0** proved items in Suites 4 & 6 changed `cert_steps` between Arm 1 and Arm 3, and **0** previously `unknown` items were proved.
Note that identical `cert_steps` does not independently prove zero `LocalIndex` hits or identify the winning tactic; future benchmark runs should log the winning tactic name and per-item `LocalIndex` hit counter directly.
In v1 (pre-`THEORIES`), 6 already-solved items produced **6 changed certificates** (**4 faster, 2 slightly slower**: `76 ms` vs `59 ms` and `61 ms`), while in v2 all 6 matched Arm 1 `cert_steps`:

| Suite | Problem ID | Arm 1 Steps (Time, v2) | v1 Pre-`THEORIES` Arm 3 Steps (Time vs v1 Arm 1) | v2 Post-`THEORIES` Arm 3 Steps (Time) |
|---|---|---:|---:|---:|
| Suite 4 | `oly_v4_rad_sum3_k3` | 325 (56 ms) | 51 (76 ms vs 59 ms; 6.4x fewer steps, slightly slower) | 325 (47 ms) |
| Suite 4 | `oly_v4_rad_sum3_k8` | 331 (58 ms) | 51 (76 ms vs 61 ms; 6.5x fewer steps, slightly slower) | 331 (56 ms) |
| Suite 4 | `oly_v4_rad_sum3_k15` | 331 (56 ms) | 51 (77 ms vs 146 ms; 6.5x fewer steps, 1.9x faster) | 331 (61 ms) |
| Suite 4 | `oly_v4_sum3_recip_k2` | 126 (7,477 ms) | 171 (541 ms vs 8,854 ms; **16.4x faster**) | 126 (7,245 ms) |
| Suite 4 | `oly_v4_sum3_recip_k3` | 128 (7,192 ms) | 164 (386 ms vs 7,381 ms; **19.1x faster**) | 128 (7,105 ms) |
| Suite 6 | `567_pdf_P298` | 1,555 (6,197 ms) | 57 (447 ms vs 6,453 ms; **27.3x fewer steps, 14.4x faster**) | 1,555 (6,308 ms) |

**Honest conclusion (facts, hypotheses, unknowns, and proposals):**
- **Facts:**
  1. All 2,766 offline replays across the 6 v2 runs passed with **0 false proofs**.
  2. Combined Suites 4 & 6 counts are Baseline **923** (`631 + 292`), Whole-goal bank **921** (`-2`), and Whole-goal + local **922** (`-1` vs Baseline, `+1` vs Arm 2). There is **no demonstrated net solve-rate gain vs baseline** from 1-variable local rewriting on Suites 4 & 6.
  3. Post-`THEORIES` scheduling plus symmetric-center pre-filtering and the 1,200 ms sub-solve cap eliminated the v1 `567_pdf_P312` timeout loss (`15,086 ms` -> `54 ms`) and `nat_china_cmo_2005_p1` slowdown (`13,013 ms` -> `1,617 ms`), and reduced Suite 6 Arm 3 wall time by 30.3% (`98.47 s` -> `68.59 s`).
- **Hypotheses (unverified pending repeated, pre-warmed runs):**
  1. The ~1.1–1.4 s latency jump on a subset of early-batch items in both Arm 2 and Arm 3—and the shared `imo_steps_imo_1983_p6_lemmas_imo_1983_p6_5_1` timeout loss—may be caused by one-time synchronous `OnceLock` replay of 2,022 lemmas on the first `try_prove` call.
  2. The single `567_neq_T98` flip (`13,971 ms` Arm 1 / `15,389 ms` Arm 2 / `13,974 ms` Arm 3) may be near-timeout scheduling jitter rather than a deterministic lemma-bank effect.
- **Unknowns:**
  1. Exact per-item winning tactic and `LocalIndex` hit count across v2 runs (not logged in the current trace schema; identical `cert_steps` alone is insufficient proof).
  2. Whether repeated, pre-warmed runs or multi-variable (2-variable homogeneous) local bounds improve solve rate on the remaining 169 Suite 4 and 258 Suite 6 `unknown` items.
- **Proposals:**
  1. Log per-item winning tactic name and `LocalIndex` hit count in `bench` traces, and run repeated pre-warmed ablations (with parallelized or pre-warmed `LemmaBank::load_files`) to test the cold-start and jitter hypotheses.
  2. Explore a strict zero-gap (`lo == 0 && hi == 0`), `<= 250 ms` pre-`THEORIES` fast path and 2-variable homogeneous local-lemma templates.

---

## 8. Reproduction Commands

### 8.1 Sharp Parametric Discovery, Certification, and Mutations (M3.1)

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
rustfmt --edition 2024 --check crates/discover/src/bin/sharp_discover.rs
cargo clippy --offline -p discover --bin sharp_discover -- -D warnings
cargo run --release --offline -p discover --bin sharp_discover
```

### 8.2 Leak-Free Local-Lemma Export (M3.2)

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo run --release --offline -p discover --bin local_lemma_export -- \
  --out results/stage3/local_lemmas.jsonl --threads 32
```

### 8.3 Equal-CPU-Budget Three-Way Ablation on Suites 4 & 6 (M3.2 v2)

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo build --release --offline -p bench
OUT=results/stage3/ablation_v2
mkdir -p "$OUT"

# Arm 1: Baseline (GENESIS_LEMMAS unset)
env -u GENESIS_LEMMAS -u GENESIS_LEMMAS_LOCAL target/release/bench run benchmarks/suite4_olympiad.jsonl \
  --threads 32 --timeout 15 --out "$OUT/arm1_suite4_scoreboard.md" \
  --traces "$OUT/arm1_suite4_traces.jsonl" --solutions-dir "$OUT/arm1_suite4_sol"
env -u GENESIS_LEMMAS -u GENESIS_LEMMAS_LOCAL target/release/bench run benchmarks/suite6_lips.jsonl \
  --threads 32 --timeout 15 --out "$OUT/arm1_suite6_scoreboard.md" \
  --traces "$OUT/arm1_suite6_traces.jsonl" --solutions-dir "$OUT/arm1_suite6_sol"

# Arm 2: Whole-goal LemmaBank only (GENESIS_LEMMAS_LOCAL=0)
GENESIS_LEMMAS=results/stage3/local_lemmas.jsonl GENESIS_LEMMAS_LOCAL=0 \
  target/release/bench run benchmarks/suite4_olympiad.jsonl \
  --threads 32 --timeout 15 --out "$OUT/arm2_suite4_scoreboard.md" \
  --traces "$OUT/arm2_suite4_traces.jsonl" --solutions-dir "$OUT/arm2_suite4_sol"
GENESIS_LEMMAS=results/stage3/local_lemmas.jsonl GENESIS_LEMMAS_LOCAL=0 \
  target/release/bench run benchmarks/suite6_lips.jsonl \
  --threads 32 --timeout 15 --out "$OUT/arm2_suite6_scoreboard.md" \
  --traces "$OUT/arm2_suite6_traces.jsonl" --solutions-dir "$OUT/arm2_suite6_sol"

# Arm 3: Whole-goal + LocalIndex (GENESIS_LEMMAS_LOCAL=1)
GENESIS_LEMMAS=results/stage3/local_lemmas.jsonl GENESIS_LEMMAS_LOCAL=1 \
  target/release/bench run benchmarks/suite4_olympiad.jsonl \
  --threads 32 --timeout 15 --out "$OUT/arm3_suite4_scoreboard.md" \
  --traces "$OUT/arm3_suite4_traces.jsonl" --solutions-dir "$OUT/arm3_suite4_sol"
GENESIS_LEMMAS=results/stage3/local_lemmas.jsonl GENESIS_LEMMAS_LOCAL=1 \
  target/release/bench run benchmarks/suite6_lips.jsonl \
  --threads 32 --timeout 15 --out "$OUT/arm3_suite6_scoreboard.md" \
  --traces "$OUT/arm3_suite6_traces.jsonl" --solutions-dir "$OUT/arm3_suite6_sol"
```

### 8.4 Offline Replay and Paired Comparison (M3.2 v2)

```sh
OUT=results/stage3/ablation_v2

# Independent pure-Rust offline replay of all 6 solution archives (target: 0 false proofs)
for arm in arm1 arm2 arm3; do
  target/release/bench replay "$OUT/${arm}_suite4_sol/suite4_olympiad_solution.jsonl.gz"
  target/release/bench replay "$OUT/${arm}_suite6_sol/suite6_lips_solution.jsonl.gz"
done

# Paired win/loss and cert_steps comparison across Arm 1, Arm 2, and Arm 3
python3 -c '
import json, pathlib
out = pathlib.Path("results/stage3/ablation_v2")
for suite in ["suite4", "suite6"]:
    arms = {
        k: {r["id"]: r for r in map(json.loads, (out / f"{k}_{suite}_traces.jsonl").open())}
        for k in ["arm1", "arm2", "arm3"]
    }
    for a, b in [("arm3", "arm1"), ("arm3", "arm2"), ("arm2", "arm1")]:
        wins = [i for i in arms[a] if arms[a][i]["evidence"] == "proved" and arms[b][i]["evidence"] != "proved"]
        losses = [i for i in arms[a] if arms[a][i]["evidence"] != "proved" and arms[b][i]["evidence"] == "proved"]
        step_diffs = [
            i for i in arms[a]
            if arms[a][i]["evidence"] == "proved" and arms[b][i]["evidence"] == "proved"
            and arms[a][i]["cert_steps"] != arms[b][i]["cert_steps"]
        ]
        print(f"{suite} {a} vs {b}: +{len(wins)}/-{len(losses)} (step_diffs={len(step_diffs)})")
'
```
