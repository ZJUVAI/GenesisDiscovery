# Track A Stage 9.3 Multi-Phase ($K = 3$) Radical Sharp Parametric Discoveries

Report date: `2027-01-01`.
Scope: Stage 9.3 Track A $K = 3$ radical and rational-radical sharp parametric inequalities in 3 and 4 variables, 3-Gate Filter (with Gate 3 actual-gap checks on `9T2`/`9T4` and surrogate-only diagnostics on `9T1`/`9T3`), pure-L0 certification through `verify::sharp_param::{verify_partitioned_piecewise_sharp, PartitionCert::ExhaustiveChainSplit}`, exact 128-bit counterexamples (`verify::verify_counterexample`), and negative mutation testing.
Source binary: [sharp_stage9.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/sharp_stage9.rs) (zero references to benchmark paths anywhere in `crates/discover/`, zero `.unwrap()` or `.expect()` calls, maximum 32 worker threads).
Trusted verifier: [sharp_param.rs](file:///data/user/GenesisDiscovery/crates/verify/src/sharp_param.rs) (100% pure Rust, zero C dependencies, zero floating-point accept or reject decisions).

Every evidence level in this report is strict and unmerged (`proved`, `disproved`, `unknown`). No novelty claim is made without an independent literature audit.

---

## 1. Executive Summary

The binary [sharp_stage9.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/sharp_stage9.rs) synthesizes and certifies four structurally distinct $K = 3$ radical / rational-radical multi-phase sharp parametric theorems (`9T1`, `9T2`, `9T3`, `9T4`), filters all four (plus two synthetic reducible decoys) through a 3-Gate Non-Reducibility Filter, disproves cross-boundary regime extensions with exact 128-bit `BigRational` counterexamples, and runs 24 negative and structural mutations (6 per theorem).

**Measured verification results (`cargo run --release --offline -p discover --bin sharp_stage9`, 32 threads, `PolyLimits::default()`):**

| Theorem ID | Domain & Constraint | Vars | Regimes ($K$) | Phase and Ordered Thresholds | Competing Extremal Geometries | Sharpness Kinds | Evidence | Ordering Steps | Regime Steps | Total L0 Steps | Replay Time | 3-Gate Filter |
|---|---|---:|---:|---|---|---|---|---:|---|---:|---:|---|
| **9T1** (3-var cyclic quad-radical denom) | $4 < b < 12, 4a > b$; $x,y,z > 0$ | 3 | 3 | $7a$ across $21 < 5 + 4b$ | Vertex $(1,0,0)$ / Edge $(1,1,0)$ / Center $(1,1,1)$ | `Bdry`, `Bdry`, `Att` | `proved` | 4 | `[224, 1110, 1028]` | 2,366 | 53.7 ms | Gates 1–2 PASS; Gate 3 `surrogate_diagnostic_only` (`non_reducibility: unknown`) |
| **9T2** (3-var simplex radical-linear) | $0 < b < 1, a > 0$; $x,y,z \ge 0$, $x+y+z=1$ | 3 | 3 | $a$ across $1 < 3 - 2b$ | Vertex $(1,0,0)$ / Edge $(1/2,1/2,0)$ / Center $(1/3,1/3,1/3)$ | `Bdry`, `Bdry`, `Att` | `proved` | 4 | `[126, 138, 64]` | 332 | 5.8 ms | PASS (Gates 1–3, actual gap) |
| **9T3** (4-var cyclic quad-radical denom) | $a > 3, b > 0$; $x,y,z,w > 0$ | 4 | 3 | $3b$ across $9 < 4a - 3$ | Adjacent $(1,1,0,0)$ / Center $(1,1,1,1)$ / Alternating $(1,0,1,0)$ | `Bdry`, `Att`, `Bdry` | `proved` | 4 | `[304, 242, 272]` | 822 | 28.1 ms | Gates 1–2 PASS; Gate 3 `surrogate_diagnostic_only` (`non_reducibility: unknown`) |
| **9T4** (3-var asymmetric sphere radical) | $0 < b < 1$; $x,y,z \ge 0$, $x^2+y^2+z^2=1$ | 3 | 3 | $a$ across $0 < 2 - 2b$ | North pole $(0,0,1)$ / Interior circle $r^* = \frac{a}{2(1-b)}$ / Equator $(4/5,3/5,0)$ | `Bdry`, `Bdry`, `Att` | `proved` | 4 | `[70, 162, 37]` | 273 | 9.7 ms | PASS (Gates 1–3, actual gap) |

**Measured totals:**
- $K = 3$ radical sharp parametric theorems verified (`proved`, `PiecewiseCoverage::ExhaustiveChainSplit`): **4 / 4** (**12** certified regimes, all with symbolic parameter-dependent thresholds).
- Total pure-L0 kernel steps replayed: **3,793** across the 4 chain theorems, plus **12** pure-L0 steps (`6 + 6`) certifying strict sub-optimality of `9T4`'s parabolic middle bound outside $[0, 2 - 2b]$ = **3,805** total L0 steps (**0** false proofs).
- Exact 128-bit cross-boundary counterexamples verified (`disproved` via `verify::verify_counterexample`): **14 / 14**.
- 3-Gate Filter:
  - Gate 1: **4 / 4** PASS (`proved` + `14/14` `disproved` cross-boundary counterexamples).
  - Gate 2 (`22` prior cores): **4 / 4** PASS (`1 / 1` synthetic decoy `rescaled_7B1` REJECTED).
  - Gate 3 (Classical-Cone Non-Combination): **2 / 4** PASS on actual gaps (`9T2`, `9T4`); **2 / 4** marked `surrogate_diagnostic_only` / `non_reducibility: unknown` (`9T1`, `9T3`, because the tested expression is a polynomial surrogate rather than the actual radical gap); `1 / 1` synthetic decoy `DECOY_CLASSICAL_CONE` REJECTED.
- Negative and structural mutations tested and rejected: **24 / 24 (100%)** (6 mutations per theorem, **0** accepted).
- End-to-end wall time: **0.28 s**.

---

## 2. 3-Gate Non-Reducibility Filter

Every candidate theorem must pass all three independent gates:

1. **Gate 1 — Distinct-Regime & Sharp-Boundary Gate:**
   - Independent replay via `verify_partitioned_piecewise_sharp` returning `EvidenceLevel::Proved`, `PiecewiseCoverage::ExhaustiveChainSplit`, and $K \ge 3$ pairwise distinct regime bound expressions.
   - Exact 128-bit `BigRational` counterexamples (`verify::verify_counterexample`, `EvidenceLevel::Disproved`) across every adjacent phase boundary (`14 / 14` verified, plus pure-L0 strict sub-optimality proofs for `9T4`'s parabolic middle regime).
2. **Gate 2 — Affine / Monomial Shift Filter:**
   - Computes canonical normalized polynomial signatures (variable count, total degree, monomial count, sorted exponent-multiset normalized to unit leading coefficient) for `22` prior Stage 3, Stage 5, and Stage 7 theorems (`A1..A3`, `B1..B2`, `C1..C2`, `5A1..5A4`, `5B1..5B2`, `5C1..5C3`, `7A1..7C2`).
   - Tests affine shifts $x_i \mapsto \alpha x_i + \beta$ ($\alpha \in \{1, 2, 1/2\}$, $\beta \in \{0, 1\}$) and monomial power maps $x_i \mapsto x_i^m$ ($m \in \{1, 2\}$).
   - **Scope limitations:** for 4-variable cores (`9T3`), combinations with $\beta \neq 0$ and $m > 1$ are skipped to avoid polynomial degree blowup, and any shifted expression that fails polynomial construction (e.g., exceeds `PolyLimits`) is treated as a non-collision rather than an error.
   - Result: `9T1..9T4` all **PASS** (`0` collisions on tested shifts); synthetic decoy `rescaled_7B1` ($x_i \mapsto 2 x_i$) is **REJECTED**.
3. **Gate 3 — Classical-Cone Non-Combination Filter:**
   - Evaluates an exact rational gap on a 10-point exact `BigRational` grid against a linearly independent classical elementary basis (AM-GM, pairwise spread $(x+y+z)^2 - 3(xy+yz+zx)$, Cauchy–Schwarz, degree-3 Schur, degree-4 Schur, and constant `1`; plus 4-var cyclic/symmetric basis for `9T3`) using exact `BigRational` Gaussian elimination.
   - **`9T2` and `9T4` (actual-gap PASS):** evaluated on exact rational points where all radicals are exact rationals (Pythagorean quadruples on the 3-simplex for `9T2`; double-Pythagorean points on the unit sphere for `9T4`). Both produce `inconsistent_exact_linear_system (outside linear span)` (**PASS**).
   - **`9T1` and `9T3` (`surrogate_diagnostic_only` / `non_reducibility: unknown`):** the tested expressions are cleared polynomial surrogates rather than the actual radical-denominator gaps $F_{a,b} - \text{bound}$ and $R_{a,b} - \text{bound}$. Therefore no non-reducibility claim is made for `9T1` or `9T3`; Gate 3 is recorded as `surrogate_diagnostic_only` (`non_reducibility: unknown`).
   - Synthetic decoy $2 S_3 + 3\big((x+y+z)^2 - 3(xy+yz+zx)\big)$ is **REJECTED** (`inside_nonnegative_classical_cone`).

---

## 3. Certified Theorems

### 3.1 Theorem `9T1` — 3-Variable Cyclic Quadratic-Radical-Denominator Envelope (`proved`)

Global parameter domain: $4 < b < 12$, $4a > b$. State domain: $x, y, z > 0$. Objective:

$$F_{a,b}(x, y, z) = \sum_{\text{cyc}} \frac{x}{\sqrt{x^2 + a(y + z)^2 - b y z}}.$$

Exhaustive chain split of $7a$ across $21 < 5 + 4b$ (ordering proof: $4(b - 4) > 0$, 4 L0 steps):
1. **Regime 0 ($7a \le 21$):** $F_{a,b} \ge 1$. Sharpness: `BoundaryLimit` along $(1, t, t)$, $q = 1$, $K = 4$ (224 L0 steps).
2. **Regime 1 ($21 \le 7a \le 5 + 4b$):** $F_{a,b} \ge \frac{2}{\sqrt{1 + a}}$. Sharpness: `BoundaryLimit` along $(1, 1, t)$, $q = 1$, $K(a, b) = 6 + \frac{1 + 4a - b}{2(4a - b)}$ (1,110 L0 steps).
3. **Regime 2 ($7a \ge 5 + 4b$):** $F_{a,b} \ge \frac{3}{\sqrt{1 + 4a - b}}$. Sharpness: `Attained` at $(1, 1, 1)$ (1,028 L0 steps).

**Pure-L0 proof mechanism:** Lifts $r_x, r_y, r_z$ and the bound radical via degree-2 `RadicalLift`. Proves 3-term Hölder $(x+y+z)^3 \le \left(\sum x/r_x\right)^2 \left(\sum x r_x^2\right)$ via two pure Cauchy–Schwarz SOS forms and `DivPosFactor` by $x+y+z > 0$, then closes each regime with exact polynomial decompositions (term-wise positive in Regime 0; degree-3 Schur via 6-branch `CaseSplitCert` in Regimes 1 and 2). Total: **2,366 L0 steps**, **53.7 ms**.

### 3.2 Theorem `9T2` — 3-Variable Simplex Radical-Linear Envelope (`proved`)

Global parameter domain: $0 < b < 1$, $a > 0$. State domain: $x, y, z \ge 0$, $x + y + z = 1$. Objective:

$$G_{a,b}(x, y, z) = \big(\sqrt{x}\sqrt{y} + \sqrt{y}\sqrt{z} + \sqrt{z}\sqrt{x}\big) + a(x^2 + y^2 + z^2) - b\sqrt{x}\sqrt{y}\sqrt{z}\big(\sqrt{x} + \sqrt{y} + \sqrt{z}\big).$$

Exhaustive chain split of $a$ across $1 < 3 - 2b$ (ordering proof: $2(1 - b) > 0$, 4 L0 steps):
1. **Regime 0 ($0 < a \le 1$):** $G_{a,b} \ge a$. Sharpness: `BoundaryLimit` along $(1 - 2t^2, t^2, t^2)$, $0 < t \le 1/2$, $q = 1$, $K = 4$ (126 L0 steps).
2. **Regime 1 ($1 \le a \le 3 - 2b$):** $G_{a,b} \ge \frac{1 + a}{2}$. Sharpness: `BoundaryLimit` along $(1/2 - t^2, 1/2 - t^2, 2t^2)$, $0 < t \le 1/2$, $q = 1$, $K = 4$ (138 L0 steps).
3. **Regime 2 ($a \ge 3 - 2b$):** $G_{a,b} \ge 1 + \frac{a - b}{3}$. Sharpness: `Attained` at $(1/3, 1/3, 1/3)$ (64 L0 steps).

**Pure-L0 proof mechanism:** Lifts $u = \sqrt{x}, v = \sqrt{y}, w = \sqrt{z}$ (`RadicalLift`, degree 2) with zero case splits. Uses $M = \sum_{\text{cyc}} uv(u - v)^2 \ge 0$ and $K = \frac{1}{2}\sum_{\text{cyc}} (u - v)^2(u + v - w)^2 + M \ge 0$ for Regimes 0 and 2, and their exact convex combination divided by $2(1 - b) > 0$ for Regime 1. Total: **332 L0 steps**, **5.8 ms**.

### 3.3 Theorem `9T3` — 4-Variable Cyclic Quadratic-Radical-Denominator Envelope (`proved`)

Global parameter domain: $a > 3$, $b > 0$. State domain: $x, y, z, w > 0$. Objective:

$$R_{a,b}(x, y, z, w) = \sum_{\text{cyc}} \frac{x}{\sqrt{x^2 + a(y + w)^2 + b z^2}}.$$

Exhaustive chain split of $3b$ across $9 < 4a - 3$ (ordering proof: $4(a - 3) > 0$, 4 L0 steps):
1. **Regime 0 ($0 < 3b \le 9$):** $R_{a,b} \ge \frac{2}{\sqrt{1 + a}}$. Sharpness: `BoundaryLimit` along $(1, 1, t, t)$, $q = 1$, $K = 2$ (304 L0 steps).
2. **Regime 1 ($9 \le 3b \le 4a - 3$):** $R_{a,b} \ge \frac{4}{\sqrt{1 + 4a + b}}$. Sharpness: `Attained` at $(1, 1, 1, 1)$ (242 L0 steps).
3. **Regime 2 ($3b \ge 4a - 3$):** $R_{a,b} \ge \frac{2}{\sqrt{1 + b}}$. Sharpness: `BoundaryLimit` along $(1, t, 1, t)$, $q = 1$, $K = 2$ (272 L0 steps).

**Pure-L0 proof mechanism:** Lifts all four cyclic square-root denominators and the bound radical, applies 4-term pure-L0 Hölder (`DivPosFactor` by $x + y + z + w > 0$), and closes all three regimes with zero-case-split 2-term SOS identities in $p = x + z$ and $q = y + w$. Total: **822 L0 steps**, **28.1 ms**.

### 3.4 Theorem `9T4` — 3-Variable Asymmetric Weighted Sphere Radical Envelope (`proved`)

Global parameter domain: $0 < b < 1$. State domain: $x, y, z \ge 0$, $x^2 + y^2 + z^2 = 1$. Objective:

$$W_{a,b}(x, y, z) = (x^2 + y^2) - a\sqrt{x^2 + y^2} - \frac{b}{25}(4x + 3y)^2.$$

Exhaustive chain split of $a$ across $0 < 2 - 2b$ (ordering proof: $2(1 - b) > 0$, 4 L0 steps):
1. **Regime 0 ($a \le 0$):** $W_{a,b} \ge 0$. Sharpness: `BoundaryLimit` along $(4t/5, 3t/5, \sqrt{1 - t^2})$, $0 < t \le 1/2$, $q = 1$, $K(a) = 1 - a$ (70 L0 steps).
2. **Regime 1 ($0 \le a \le 2 - 2b$):** $W_{a,b} \ge -\frac{a^2}{4(1 - b)}$. Sharpness: `BoundaryLimit` along the interior rational-radical sphere curve with radius $r(t) = \frac{a(1 - t) + (1 - b)t}{2(1 - b)}$, $0 < t \le 1/2$, quadratic squeeze $q = 2$, $K = 1$ (162 L0 steps).
3. **Regime 2 ($a \ge 2 - 2b$):** $W_{a,b} \ge 1 - a - b$. Sharpness: `Attained` at the asymmetric rational equator point $(4/5, 3/5, 0)$ (37 L0 steps).

**Pure-L0 proof mechanism:** Lifts $r = \sqrt{x^2 + y^2}$ (`RadicalLift`, degree 2) and applies $(4x + 3y)^2 + (3x - 4y)^2 = 25(x^2 + y^2)$ with zero case splits. Regime 2 proves $1 - r \ge 0$ via `NonNegSquareDiff` from $1 - r^2 = z^2 \ge 0$. Strict sub-optimality of the parabolic Regime 1 bound outside $[0, 2 - 2b]$ is proved in `6 + 6 = 12` additional pure-L0 steps. Total: **273 L0 steps** (+ 12 sub-optimality), **9.7 ms**.

---

## 4. Negative Mutation Battery (`24 / 24` Rejected)

Six mutations were executed per theorem (24 total):
- Tighten Regime 0 bound by $+1/100$ (4 / 4 rejected).
- Loosen Regime 0 bound by $-1/100$ (4 / 4 rejected).
- Tighten Regime 1 bound by $+1/100$ (4 / 4 rejected).
- Tighten Regime 2 bound by $+1/100$ (4 / 4 rejected).
- Strict-strict coverage gap at $\tau_1$ (`RegimeCoverageGap`, 4 / 4 rejected).
- Truncate chain from $K = 3$ to $K = 2$ (`RegimeCoverageGap`, 4 / 4 rejected).
