# Row 138 Focused Campaign (Milestone M2.2)

Date: `2027-01-01`
Evidence status of Row 138: **`proved`** (upgraded from `numeric` in Stage 8.2b via the pure-Rust `ShiftDeformedTwoIndexSumCert` certificate in [`verify/src/deform_series.rs`](../crates/verify/src/deform_series.rs) and [`discover/src/bin/track_b_stage8.rs`](../crates/discover/src/bin/track_b_stage8.rs); see [`TRACK_B_STAGE8_DISCOVERIES.md`](TRACK_B_STAGE8_DISCOVERIES.md)).
Literature status: **`Known`** (`0` novelty credit; exact match to Chen–Liu–Lu, `arXiv:2610.16844`, Thm. 1.2 & Thm. 2.6, using Cor. 2.5; full-text L2 audit recorded in [`STAGE8_L2_AUDIT.md`](STAGE8_L2_AUDIT.md)).

> [!NOTE]
> The Milestone M2.2 negative results below remain exact and valid for the non-deformed Markov-WZ boxes they searched. The unconditional pure-Rust proof of Row 138 instead uses a **mixed-slope shift-deformed** (`t = k + s`) WZ certificate (`max_s = 4`), whose `[s^1]` Taylor coefficient yields Row 138 directly with `0` harmonic symbols and whose `[s^2..s^4]` coefficients yield harmonic-weighted inverse-binomial identities for `-(45/8)*zeta(4)`, `(31/2)*zeta(5)`, and `-(315/8)*zeta(6)`.

## 1. Summary of Facts

This campaign searched for a coupled or polynomial-multiplier Markov-Wilf-Zeilberger (Markov-WZ) proof of Row 138. All accept and reject decisions used exact `BigRational` arithmetic in [`row138_campaign.rs`](../crates/discover/src/bin/row138_campaign.rs).

- Total boundary-pinned `BigRational` linear systems solved: `19,322`.
- Independently verified dual infeasibility certificates (`y^T A = 0` and `y^T b != 0`): `19,322` (`100%`).
- Non-degenerate Markov-WZ proofs found: `0`.
- Solver or verification errors: `0`.
- Family 3 homogeneous nullspace systems solved (`A x = 0`, no boundaries): `64` (`49` independently verified exact full-column-rank left-inverses `L A = I`; `15` finite-grid nontrivial nullspaces on `F3[cm]`, `F3[k_shifted_cm_one]`, and `F3[pure_quarter]`).
- Positive control (`Row 140` shifted-WZ kernel from [`SHIFTED_WZ.md`](../tools/v9/SHIFTED_WZ.md)): passed (`P(0, 0) = 1`, `36` independent interior checks).
- Negative control (`Row 140` kernel against Row 138 boundary): passed (verified dual certificate, `nnz = 6`, `max_bits = 15`).
- Wall time on `32` threads (`--release --offline`): `22.56s`.

## 2. Corrected Statement and Exact Term Verification

Row 138 is the identity

$$\sum_{n=1}^{\infty} \frac{4^n (3n - 1)}{n^3 (2n - 1) \binom{2n}{n}^2} = 2\,{}_6F_5\!\left[\begin{matrix}1,1,1,1,\frac{1}{2},\frac{5}{3}\\2,\frac{3}{2},\frac{3}{2},\frac{3}{2},\frac{2}{3}\end{matrix};\frac{1}{4}\right] = \frac{7}{4}\,\zeta(3).$$

With $m = n - 1 \ge 0$, define the hypergeometric sequence $c_m$ by

$$c_m = \frac{(1)_m^2}{4^m \left(\frac{3}{2}\right)_m^2}, \qquad c_0 = 1, \qquad \frac{c_{m+1}}{c_m} = \frac{(m+1)^2}{(2m+3)^2}.$$

In [`BETA_PAIR.md`](../tools/v9/BETA_PAIR.md) notation, the $k = 0$ boundary is

$$G(m, 0) = c_m \left(\frac{1}{m+1} + \frac{1}{2m+1}\right) = c_m \frac{3m+2}{(m+1)(2m+1)}.$$

The binary [`row138_campaign.rs`](../crates/discover/src/bin/row138_campaign.rs) verified in exact `BigRational` arithmetic that the binomial form, the ${}_6F_5(1/4)$ form, and the $c_m$ form agree identically for all $n = 1, \dots, 20$. The first six exact terms are:

| $n$ | $m$ | Exact Term |
|---:|---:|---|
| `1` | `0` | `2` |
| `2` | `1` | `5/54` |
| `3` | `2` | `32/3375` |
| `4` | `3` | `11/8575` |
| `5` | `4` | `128/637875` |
| `6` | `5` | `544/15848217` |

Two target $m = 0$ boundaries from the search agenda are algebraically identical for all $k \ge 0$ because $4(k + 1/2)^3 = (2k+1)^3 / 2$; the binary also checked their exact `BigRational` equality directly for $k = 0, \dots, 20$:

$$\frac{1}{4\left(k + \frac{1}{2}\right)^3} = \frac{2}{(2k+1)^3}, \qquad \sum_{k=0}^{\infty} \frac{2}{(2k+1)^3} = 2 \cdot \frac{7}{8}\,\zeta(3) = \frac{7}{4}\,\zeta(3).$$

An independent 50-digit check (`120` terms of $c_m$) confirmed that $S_1 + S_2$ agrees with $(7/4)\,\zeta(3)$ to `48` decimal digits (`diff = -5e-49`), where $S_1 = \sum_{m \ge 0} c_m / (m+1) \approx 1.0624540374701404$ and $S_2 = \sum_{m \ge 0} c_m / (2m+1) \approx 1.0411455430591496$.

## 3. Prior Excluded Regions (Do Not Repeat)

Earlier studies in `tools/v9/` established the following exclusions for Row 138:

- [`BETA_PAIR.md`](../tools/v9/BETA_PAIR.md) Studies `414-416`: differential operator reduction of $f(x) = 4 \sum_{n \ge 1} J_{n-1}^2 x^{2n-1}$ leaves residual $1/x + 4$. Row 138 is equivalent to $8A(1/2) + 2B(1/2) = A(1) + B(1) = 7\zeta(3)$.
- [`BETA_PAIR.md`](../tools/v9/BETA_PAIR.md) Study `417`: no rational change of variable preserves the homogeneous differential equation $(x(1-x^2)f')' - xf = 0$ and maps $1/2$ to $1$.
- [`BETA_PAIR.md`](../tools/v9/BETA_PAIR.md) Studies `418-426`: adjoint pairing and the reflected partner with $h = -1$ yield an identity whose convolution cancels identically without constraining $\sum c_m a(m)$.
- [`DOUGALL.md`](../tools/v9/DOUGALL.md) Studies `162-163`: the 4-length Dougall ${}_5F_4$ screen matched rate $(A, C, D) = (2, 1, 1)$ but had `0` offset matches.
- [`DIAGONAL.md`](../tools/v9/DIAGONAL.md) Study `269`: modular screen over `34,540` cubic-denominator diagonal trials found `0` candidates (`b = 1, 2, 3`).
- [`ORIGIN_FILTER.md`](../tools/v9/ORIGIN_FILTER.md) Studies `285-286` and [`ORIGIN_RATE.md`](../tools/v9/ORIGIN_RATE.md) Study `287`: for any rational-slope product with a surviving repeated pole at $m = -h$, the necessary limiting absolute rate is `4`, `1/64`, or `1/4` (never `1`).

## 4. Exact Markov-WZ Search Design and Verification Method

We search for bivariate hypergeometric pairs $(F, G)$ that satisfy the telescoping equation

$$\Delta_m F(m, k) = \Delta_k G(m, k),$$

where $\Delta_m F(m, k) = F(m + s_m, k) - F(m, k)$ and $\Delta_k G(m, k) = G(m, k + s_k) - G(m, k)$ (primary search uses unit steps $s_m = s_k = 1$; Family 3 also tests multi-step pairs $(1, 2), (2, 1), (2, 2)$). For a kernel $H(m, k)$ with rational step ratios $A(m, k) = H(m+1, k)/H(m, k)$ and $B(m, k) = H(m, k+1)/H(m, k)$, we set

$$F(m, k) = \sigma^k H(m, k) \frac{P(m, k)}{D_F(m, k)}, \qquad G(m, k) = \sigma^k H(m, k) \frac{R(m, k)}{D_G(m, k)},$$

with $\sigma \in \{+1, -1\}$ and bivariate polynomials $P(m, k), R(m, k)$ of bounded bidegrees. All `200` kernel commutation checks $A(m, k) B(m+1, k) = B(m, k) A(m, k+1)$ passed on representative kernels.

### Boundary Targets and Batch Matrix

Across the campaign, five boundary modes are defined:

1. `OddCube` ($\sigma = +1$): $F(0, k) = \frac{1}{4(k+1/2)^3} = \frac{2}{(2k+1)^3}$ and $G(m, 0) = c_m (\frac{1}{m+1} + \frac{1}{2m+1})$.
2. `IntCube` ($\sigma = +1$): $F(0, k) = \frac{7}{4(k+1)^3}$ and $G(m, 0) = c_m (\frac{1}{m+1} + \frac{1}{2m+1})$.
3. `AltIntCube` ($\sigma = -1$): $F(0, k) = \frac{7}{3}\frac{(-1)^k}{(k+1)^3}$ and $G(m, 0) = c_m (\frac{1}{m+1} + \frac{1}{2m+1})$.
4. `FreeNonAlt` ($\sigma = +1$): $G(m, 0)$ pinned to Row 138, $F(0, k)$ unconstrained except for the exact necessary $k \to \infty$ decay linear constraints at $m = 0$ (since $H(0, k) = 1$, $\lim_{k \to \infty} F(0, k) = 0$ requires $\deg_k P(0, k) < \deg_k D_F(0, k)$, and $\lim_{k \to \infty} G(0, k) = 0$ requires $\deg_k R(0, k) < \deg_k D_G(0, k)$).
5. `FreeAlt` ($\sigma = -1$): same as `FreeNonAlt` with alternating sign $\sigma = -1$.

Not every batch tests every boundary mode. The exact batch matrix implemented in [`row138_campaign.rs`](../crates/discover/src/bin/row138_campaign.rs) is:

- `Family1` (`15` tasks per kernel $\times$ `314` kernels = `4,710`): `OddCube` (`OddFixed`, `OddDiagCube`, `OddMixed`), `IntCube` (`IntFixed`, `IntDiagCube`, `IntMixed`), `AltIntCube` (`IntFixed`, `IntDiagCube`, `IntMixed`), `FreeNonAlt` (`OddDiagCube`, `IntDiagCube`, `PolyFree`), and `FreeAlt` (`OddDiagCube`, `IntDiagCube`, `PolyFree`).
- `Family2` (`5` tasks per kernel $\times$ `2,216` kernels = `11,080`): `OddCube` (`OddDiagCube`, `OddFixed`), `IntCube` (`IntDiagCube`), `AltIntCube` (`IntDiagCube`), and `FreeNonAlt` (`OddDiagCube`). `Family2` does not test `FreeAlt`.
- `Family2-Norm-HighDeg` (`3` tasks per kernel $\times$ `1,108` $k = 0$-normalized kernels = `3,324`): only the three fixed boundaries `OddCube` (`OddDiagCube`), `IntCube` (`IntDiagCube`), and `AltIntCube` (`IntDiagCube`). It does not test `FreeNonAlt` or `FreeAlt`.
- `Family3` (`17` tasks per kernel $\times$ `8` kernels = `136`): `OddCube` (`OddDiagCube`, `Fam3OddBound`, `Fam3CombinedOdd`), `IntCube` (`IntDiagCube`, `Fam3IntBound`, `Fam3CombinedInt`), `AltIntCube` (`IntDiagCube`, `Fam3IntBound`, `Fam3CombinedInt`), `FreeNonAlt` (`Fam3Lin`, `Fam3Sq`, `Fam3CombinedOdd`, `PolyFree`), and `FreeAlt` (`Fam3Lin`, `Fam3Sq`, `Fam3CombinedOdd`, `PolyFree`).
- `Family3-MultiStep` (`9` tasks per kernel $\times$ `8` kernels = `72`): only the three fixed boundaries `OddCube` (`OddDiagCube`), `IntCube` (`IntDiagCube`), and `AltIntCube` (`IntDiagCube`) across the three step pairs `(1, 2)`, `(2, 1)`, and `(2, 2)`. It does not test `FreeNonAlt` or `FreeAlt`.

### Exact Certification

- **Dual infeasibility certificate**: Forward `BigRational` Gaussian elimination records elementary row operations on `[A | b]`. When elimination produces a zero row in `A` with a nonzero right-hand side, reverse replay reconstructs an exact normalized vector `y`. An independent routine then checks `y^T A == 0` (every column) and `y^T b != 0` directly against the untouched original `(A, b)`.
- **Full-column-rank nullspace witness**: For homogeneous systems `A x = 0`, exact Gauss-Jordan elimination constructs a left-inverse `L` and independently verifies `L A == I` against the untouched original `A`. This proves $\ker(A) = \{0\}$.

## 5. Searched Boxes and Measured Results

For Families 1 and 2, every Pochhammer configuration was tested in both **raw** form and **$k = 0$-normalized** form (dividing by the $k = 0$ Pochhammer value so $H(m, 0) = c_m$ identically; for example, the $k = 0$-normalized Family 2 kernel with shifts $(1, 1)/(3/2, 3/2)$ is $(k+1)_m^2 / (4^m (k+3/2)_m^2)$).

| Batch | Kernel Space | Degree Box `(dm_P, dk_P; dm_R, dk_R)` | Tasks | Dual Excluded | Solutions | Errors | Max `nnz` | Max Bits | Time (s) |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| `Family1` | `314` kernels: $c_m (k+a)_{um}/(k+b)_{vm}$, $u, v \in [0, 3]$, $a, b \in \{\frac{1}{2}, 1, \frac{3}{2}, 2\}$ (raw + norm) | `(3, 3; 3, 3)` | `4,710` | `4,710` | `0` | `0` | `33` | `332` | `7.51` |
| `Family2` | `2,216` non-cancelling kernels: $c_m \frac{(k+a_1)_{u_1 m}(k+a_2)_{u_2 m}}{(k+b_1)_{v_1 m}(k+b_2)_{v_2 m}}$, $u_1+u_2 = v_1+v_2 \le 4$ (raw + norm) | `(2, 2; 2, 2)` | `11,080` | `11,080` | `0` | `0` | `19` | `217` | `3.91` |
| `Family2-Norm-HighDeg` | All `1,108` $k = 0$-normalized Family 2 kernels ($S \in \{2, 3, 4\}$) | `(3, 3; 3, 3)` | `3,324` | `3,324` | `0` | `0` | `32` | `268` | `3.34` |
| `Family3` | `8` rate-`1/4` kernels (`c_m`, single/double $k$-shifted $c_m$, half-shifted, negative-slope $(1+k)_m/(3/2-k)_m$, doubled denominator, pure $(1/4)^m$) with `(2k+1+2m)` and `(k+m+1)^2` denominators | `(3, 3; 4, 4)` | `136` | `136` | `0` | `0` | `42` | `626` | `0.77` |
| `Family3-MultiStep` | Same `8` Family 3 kernels with `(m_step, k_step)` in `{(1, 2), (2, 1), (2, 2)}` | `(3, 3; 4, 4)` | `72` | `72` | `0` | `0` | `14` | `174` | `0.20` |
| **Total Boundary-Pinned** | **All searched families** | — | **`19,322`** | **`19,322`** | **`0`** | **`0`** | **`42`** | **`626`** | **`15.73`** |

### Unconstrained `FreeNonAlt` Non-Decaying Artifacts (Observed Before Adding $k \to \infty$ Decay)

In a preliminary run without the $k \to \infty$ boundary-decay linear equations, `6` of the `3,190` `FreeNonAlt` tasks (within the `19,322` total boundary-pinned tasks across all five modes) admitted exact rational solutions on the extended grid. Inspection proved that all `6` failed $\lim_{k \to \infty} G(m, k) = 0$:

1. Five tasks (`F1[raw]` and `F1[norm]` at $u = v = 0$; `F1[norm]` at $u = v = 1, (a, b) \in \{(3/2, 1/2), (2, 1)\}$; and `F2[norm]` at $S = 2, [3/2, 3/2]/[1/2, 1/2]$) had unique solution $P(m, k) \equiv 0$ (so $F(m, k) \equiv 0$) and $G(m, k) \equiv G(m, 0)$ (constant in $k$, non-decaying).
2. One task (`F3[cm]` with $D_F = 1, D_G = (m+1)(2m+1)$) yielded the non-decaying polynomial pair
   $$F(m, k) = -\frac{1}{6} c_m (2m+1)^2, \qquad G(m, k) = G(m, 0) + \frac{k}{6} c_m (3m^2 + 2m).$$
   Here $\Delta_k G = \frac{1}{6} c_m (3m^2 + 2m) = \Delta_m F$ recovers the single-variable telescoping polynomial $M(m) = 3m^2 + 2m$ from [`BETA_PAIR.md`](../tools/v9/BETA_PAIR.md) Study 423, but both $\sum_{k \ge 0} F(0, k)$ and $\lim_{k \to \infty} G(m, k)$ diverge.

Adding the exact necessary $k \to \infty$ decay equations at $m = 0$ converted all `6` cases into verified dual infeasibility certificates (total `19,322 / 19,322`).

### Family 3 Homogeneous Nullspace Checks (`A x = 0`, No Boundaries)

Across the `64` Family 3 homogeneous tasks (`8` kernels $\times$ `4` denominator templates $\times$ `2` sign choices $\sigma \in \{+1, -1\}$, degree box `(3, 3; 4, 4)`, wall time `6.74s`):

- `49` tasks had verified exact full-column-rank left-inverses (`L A = I`), proving that zero nonzero WZ pairs exist in those boxes even with completely arbitrary boundaries.
- `15` tasks had nonzero nullspaces on the extended finite grid (`m, k <= 14`) across `F3[cm]`, `F3[k_shifted_cm_one]`, and `F3[pure_quarter]`, with dimensions `1` to `13`. A nonzero nullspace on a finite grid does not establish a global bivariate WZ identity without a sufficient cleared-polynomial degree bound or symbolic identity replay. Note also that the homogeneous denominator templates (`Fam3Lin`, `Fam3Sq`, `OddDiagCube`, `IntDiagCube`) differ from the boundary-pinned `Family3` template assignments: `Fam3Lin` and `Fam3Sq` were dual-excluded in `Family3` under `FreeNonAlt`/`FreeAlt`, whereas `OddDiagCube` and `IntDiagCube` were dual-excluded in `Family3` on the fixed boundaries (`OddCube`, `IntCube`, `AltIntCube`) rather than on `FreeNonAlt`/`FreeAlt`.

## 6. Whipple, Dougall, ${}_6F_5$, and Elliptic Period Obstruction

The binary [`row138_campaign.rs`](../crates/discover/src/bin/row138_campaign.rs) verified the following structural obstructions in exact `BigRational` arithmetic:

1. **Not well-poised**: For ${}_6F_5(1, 1, 1, 1, 1/2, 5/3; 2, 3/2, 3/2, 3/2, 2/3; 1/4)$, the parameter sums are $\sum A = 37/6$ and $\sum B = 43/6$ (parametric excess $s = 1$, argument $z = 1/4$). A well-poised pairing $a_j + b_j = 1 + a_1$ requires $a_1 = (\sum A + \sum B - 5)/6 = 25/18$, which is not in $A$. Thus classical well-poised Whipple ${}_7F_6(1)$, Dougall ${}_5F_4(1)$, and Bailey ${}_9F_8(1)$ transformations do not apply directly.
2. **No rational Whipple quadratic preimage**: The Whipple quadratic argument maps $w = \pm 4z / (1 \pm z)^2 = 1/4$ (taking the upper signs together or the lower signs together) yield $z^2 \mp 14z + 1 = 0$ with discriminant `192` ($64 \cdot 3$, not a perfect square in $\mathbb{Q}$). No rational preimage $z \in \mathbb{Q}$ exists.
3. **Exact ${}_4F_3(1/4)$ decomposition**: Since $\frac{3m+2}{(m+1)(2m+1)} = \frac{1}{m+1} + \frac{1}{2m+1}$, Row 138 splits identically (verified through $m = 20$) as
   $$S = S_1 + S_2 = {}_4F_3\!\left[\begin{matrix}1,1,1,1\\2,\frac{3}{2},\frac{3}{2}\end{matrix};\frac{1}{4}\right] + {}_4F_3\!\left[\begin{matrix}1,1,1,\frac{1}{2}\\\frac{3}{2},\frac{3}{2},\frac{3}{2}\end{matrix};\frac{1}{4}\right].$$
   Using the beta-moment integral $J_m = \int_0^1 (1 - t^2)^m\,dt$, these two parts equal
   $$S_1 = 4 \int_0^1 \frac{\arcsin(u/2)^2}{u\sqrt{1 - u^2}}\,du, \qquad S_2 = 2 \int_0^1 \frac{\arcsin(u/2)\arccos(u)}{u\sqrt{1 - u^2/4}}\,du.$$
   An exploratory 40-digit PSLQ search found no integer relation between $S_1$ and the tested finite bases $\{\zeta(3), \pi G, \pi\,\mathrm{Cl}_2(\pi/3), \pi^2 \ln 2, \ln^3 2, \pi^3, \mathrm{Li}_3(1/2)\}$ or $\{\zeta(3), \pi G, \pi\,\mathrm{Cl}_2(\pi/3), K(1/2)\ln 2, K(1/2)\pi, E(1/2)\pi, K(1/2)^2, K(1/2)E(1/2), E(1/2)^2\}$. A failed finite-basis PSLQ search does not prove linear independence or unique cancellation.
4. **Elliptic Picard-Fuchs homogeneous period**: The generating function $f(x) = 4 \sum_{m \ge 0} J_m^2 x^{2m+1}$ satisfies the inhomogeneous second-order Picard-Fuchs equation $L[f] = 4$, where $D = x \frac{d}{dx}$ and
   $$L = \frac{D^2 - x^2 (D+1)^2}{x}.$$
   The binary verified through order `40` that $L[f] = 4$ and $L[{}_2F_1(1/2, 1/2; 1; x^2)] = 0$. Hence the homogeneous kernel of $L$ is spanned by the complete elliptic integrals $K(x) = \frac{\pi}{2}\,{}_2F_1(1/2, 1/2; 1; x^2)$ and $K'(x)$. At $x = 1/2$, $K(1/2)$ is a non-elementary elliptic period, whereas Row 138 (historical Milestone M2.2 `numeric` status; subsequently `proved` in Stage 8.2b via `ShiftDeformedTwoIndexSumCert`) gives $4(S_1 + S_2) = 8A(1/2) + 2B(1/2) = 7\zeta(3) = A(1) + B(1)$. By [`BETA_PAIR.md`](../tools/v9/BETA_PAIR.md) Study 417, no rational map preserves the Schwarzian potential of $L$ and moves $1/2$ to $1$.

## 7. Historical Milestone M2.2 Targeted Literature Check (`2027-01-01`)

> [!NOTE]
> This section records the initial Milestone M2.2 web-summary check before Stage 8.2b. It is superseded by the full-text L2 arXiv audit in [`STAGE8_L2_AUDIT.md`](STAGE8_L2_AUDIT.md), which matched Row 138 identically to Chen–Liu–Lu, `arXiv:2610.16844` (Thm. 1.2 & Thm. 2.6, **`Known`**, `0` novelty credit).

Web and arXiv queries were run on `2027-01-01` across the target references:

| Reference / Query Focus | Query Result (Measured on `2027-01-01`) | Match to Row 138? |
|---|---|---|
| Kam Cheong Au, `arXiv:2312.14051` (*Wilf-Zeilberger seeds and non-trivial hypergeometric identities*) | Example XII evaluates $\sum_{n \ge 1} (-1/8)^n \frac{(1)_n^3}{(1/2)_n^3} \frac{3n-1}{n^3} = -2 L_{-4}(2)$ (rate $-1/8$, Catalan constant, not rate $1/4$ and $\zeta(3)$). | No exact match found in query summaries. |
| Kam Cheong Au, `arXiv:2602.08721` (*Discovering hypergeometric series with harmonic numbers via Wilf-Zeilberger seeds*) | Focuses on harmonic-number series and multiple zeta values via auxiliary-parameter WZ seeds. | No exact match found in query summaries. |
| Qing-Hu Hou & Zhi-Wei Sun, `arXiv:2604.15172` (*Evaluations of some series via the WZ method*) | Proves Row 140 (Remark 1.5, rate $1/16$, citing Chu-Zhang Example 11) and Row 131 (Remark 1.4, citing Chu-Zhang Example 24) via WZ seeds. | No exact match to Row 138 (rate $1/4$) found in query summaries. |
| Kh. & T. Hessami Pilehrood, `arXiv:0801.3310` (*Simultaneous generation for zeta values by the Markov-WZ method*) | Derives bivariate Markov-WZ generating functions for odd zeta values at geometric rate $2^{-10}$. | No exact match to Row 138 (rate $1/4$). |
| W. Chu & W. Zhang (2014), *Math. Comp.* 83(285), 475-512 (*Accelerating Dougall's ${}_5F_4$-sum...*) | Example 11 gives Row 140: $\sum_{n \ge 1} \frac{30n - 11}{n^3 (2n - 1) \binom{2n}{n}^2} = 4\zeta(3)$ (rate $1/16$, proved in [`SHIFTED_WZ.md`](../tools/v9/SHIFTED_WZ.md) and Hou-Sun `arXiv:2604.15172` Remark 1.5); Example 24 gives Row 131. | No exact match to Row 138 found in query summaries; `DOUGALL.md` Study 162 found `0` offset matches for Row 138 in 4-length Dougall ${}_5F_4$. |
| Zhi-Wei Sun & `site:arxiv.org` exact-term queries (`"3n-1" "2n-1" "zeta(3)" "4^n"`, `"6F5" "5/3" "2/3" "1/4" "zeta(3)"`) | No arXiv preprint matched all four literal tokens simultaneously; related papers evaluate $\sum 2^{4n}/(\binom{2n}{n}^2 (2n+1)^3) = -\pi G + \frac{7}{2}\zeta(3)$ and $\int_0^1 \frac{\arcsin(x)\arccos(x)}{x}\,dx = \frac{7}{8}\zeta(3)$. | No exact match found. |

**Historical Milestone M2.2 unknowns note**: At Milestone M2.2, web search summaries did not index every equation inside PDF bodies, so no novelty claim was made. Stage 8.2b subsequently completed full-text inspection of `arXiv:2610.16844`, `2312.14051`, and `2602.08721` (see [`STAGE8_L2_AUDIT.md`](STAGE8_L2_AUDIT.md)) and classified Row 138 as **`Known`**.

## 8. Historical Milestone M2.2 Open Proposals (Resolved by Stage 8.2b)

> [!NOTE]
> These three directions were recorded at Milestone M2.2 while Row 138 was still `numeric`. Direction #2 (auxiliary-parameter WZ deformation) subsequently succeeded in Stage 8.2b via the pure-Rust `ShiftDeformedTwoIndexSumCert` (`t = k + s`, `max_s = 4`; see [`TRACK_B_STAGE8_DISCOVERIES.md`](TRACK_B_STAGE8_DISCOVERIES.md)).

The Milestone M2.2 facts above excluded all `19,322` tested single-kernel Markov-WZ boxes in Families 1, 2, and 3, leaving three directions at that milestone:

1. **Analytic integral / Fourier-Clausen proof on $S_1 + S_2$**: Transform the coupled arcsin-arccos integral $S_1 + S_2 = 4 \int_0^1 \frac{\arcsin(u/2)^2}{u\sqrt{1-u^2}}\,du + 2 \int_0^1 \frac{\arcsin(u/2)\arccos(u)}{u\sqrt{1-u^2/4}}\,du$ directly into $2 \int_0^1 \frac{\arcsin(x)\arccos(x)}{x}\,dx = \frac{7}{4}\zeta(3)$ via complex contour or polylogarithmic functional equations (e.g., $\mathrm{Li}_3$ / Clausen identities on the 6th-root-of-unity circle where $2\sin\theta = |1 - e^{2i\theta}|$).
2. **Higher-order / multi-term WZ or Au WZ-seed parameter extraction**: Test whether Row 138 arises as a derivative with respect to an auxiliary parameter $\alpha$ at $\alpha = 0$ (as in Au `arXiv:2312.14051`), or from a non-hypergeometric / $2 \times 2$ matrix Markov-WZ system coupling $A(x)$ and $B(x)$.
3. **Modular / elliptic regulator reduction**: Exploit the Picard-Fuchs structure $L[f] = 4$ with elliptic curve family $E_x$ at the special point $x = 1/2$ (modular parameter where $k^2 = 1/4$) to express $8A(1/2) + 2B(1/2)$ as a Mahler measure / regulator period directly equal to $7\zeta(3)$.

## 9. Reproducibility

```sh
export PATH="$HOME/.cargo/bin:$PATH"
cargo fmt --all -- --check
cargo clippy --offline -p discover --bin row138_campaign -- -D warnings
cargo run --release --offline -p discover --bin row138_campaign
```
