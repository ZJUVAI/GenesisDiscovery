# Track B Stage 10.2 Discoveries: CMF Trajectory Rays, Non-Bauer-Muir Coboundary Accelerators, and Pure-Rust Irrationality-Measure Families

Date: `2027-01-01`
Discovery binary: [`crates/discover/src/bin/track_b_stage10.rs`](../crates/discover/src/bin/track_b_stage10.rs) (pure Rust, zero `.unwrap()`/`.expect()`, zero `benchmarks/` references, capped at `<= 32` worker threads)
Trusted pure-Rust verifiers (zero C dependencies):
- [`crates/verify/src/pcf/cmf_pcf.rs`](../crates/verify/src/pcf/cmf_pcf.rs): `verify_cmf_trajectory_pcf`, `verify_coboundary_parametric_pcf`
- [`crates/verify/src/pcf/irrationality.rs`](../crates/verify/src/pcf/irrationality.rs): `verify_pcf_irrationality`

Reproducibility commands (`<= 32` threads):
```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo run --release --offline -p discover --bin track_b_stage10
```

Measured wall time (`32` threads, `--release --offline`): **`42.297 s`** (`setup 0.491 s`, `Lane 10A 15.253 s`, `Lane 10B 24.844 s`, `Lane 10C 1.707 s`).

This report keeps evidence levels strictly separate (`proved`, `checked`, `numeric`). No mathematical novelty claim is made without a full literature and OEIS audit.

---

## 1. Executive Summary

| Lane | Pure-Rust Verifier | Scanned | Deduped Out | Verified Families | Evidence Breakdown | Negative Mutations Rejected | Wall Time |
|---|---|---:|---:|---:|---|---:|---:|
| **Lane 10A — 2x2 & 3x3 CMF Trajectory Rays** | `verify_cmf_trajectory_pcf` | `181` | `6` | **`31`** (`24` 2x2 + `7` dense 3x3) | **`31` `proved`** (CMF cocycle + trajectory coboundary + `TailBound` + limit proof); `7` high-SNR PSLQ constant identifications (`numeric`, `635–640` bits) | **`186 / 186`** (`6` per family, `100%`) | `15.25 s` |
| **Lane 10B — Non-Bauer-Muir 2x2 Coboundary Accelerators** | `verify_coboundary_parametric_pcf` | `26` | `2` | **`9`** (`6` Stride-3 + `3` Stride-2 Rational-$U$) | **`9` `proved`** (all real $p \ge p_{\min}$, `is_non_bauer_muir == true`, `U[1][0] != 0`, strict proved `rho` reduction) | **`54 / 54`** (`6` per family, `100%`) | `24.84 s` |
| **Lane 10C — Irrationality & Measure Families** | `verify_pcf_irrationality` | `43` | `1` | **`40`** (`27` `PolyDivisibility` + `13` `AperyLcmCleared`) | **`27` `proved`** (`12` sharp-$\mu$ down to $\mu \le 201/100$ + `15` transcendental irrationality) + **`13` `checked`** (`6` $\ln$ + `7` $\arctan$ effective $\mu$) | **`240 / 240`** (`6` per family, `100%`) | `1.71 s` |
| **Total** | `crates/verify/src/pcf/` | **`250`** | **`9`** | **`80`** | **`67` `proved`**, **`13` `checked`** | **`480 / 480`** (**`100%`**, `0` accepted) | **`42.30 s`** |

---

## 2. Deduplication Policy (`TrackBRegistry` + Stage 4/6 `6C-1..3` Exclusion)

Every candidate PCF across Lanes 10A, 10B, and 10C passed three exact deduplication filters before acceptance:

1. **`TrackBRegistry::load_default()` (`32` reference PCF classes, `800` indexed 13-ratio tail keys over shifts `12..=36`)**:
   - Computes the scaling-invariant exact `BigRational` 13-element tail ratio vector $[a_{j+k}/(b_{j+k} b_{j+k-1})]_{k=1}^{13}$ across every offset $j \in [12, 36]$.
   - Rejects any candidate that matches any of the `800` reference vectors, ignoring constant labels and Möbius prefactors.
   - Runs `TrackBRegistry::classify_pcf` exact-key checks on concrete override-free candidates.
2. **Explicit Stage 4/6 `6C-1..3` Exclusion (`8,800` indexed tail keys)**:
   - Precomputes all 13-ratio tail vectors across $p \in \{2, 3, 4, 5, 6, 7, 8, 10\}$ and shifts $j \in [12, 36]$ for:
     - `6C-1 / 4A`: ${}_2F_1(1, 1; r + 1/2; -1/(4p))$ ($r \in 1..=4$, depths $0..=4$),
     - `6C-2 / 4B-1`: Lerch-$\arctan$ ($q \in \{2, 3, 4\}$) and cubic companion $2x$ (depths $0..=3$),
     - `6C-3 / 4B-4`: Algebraic roots $(1 + 1/p)^{-1/q}$ ($q \in \{2, 3\}$, depths $0..=3$).
   - Rejects any Stage 10 candidate (or specialization at $p \in \{2, 3, 5, 10\}$) that matches any `6C-1..3` tail signature.
3. **Internal Stage-10 Möbius/Scaling Deduplication**:
   - Registers all 25 shifted tail ratio vectors ($j \in [12, 36]$) of each accepted Stage 10 family and rejects later equivalent trajectories.
   - Measured exclusions: `6` in Lane 10A, `2` in Lane 10B, `1` in Lane 10C (`9` total).

---

## 3. Lane 10A — 2x2 and 3x3 CMF Trajectory Rays (`31` `Proved`, `186/186` Mutations Rejected)

### 3.1 CMF Cocycles Searched

A *Conservative Matrix Field (CMF)* is a pair of polynomial matrices $(M_x(x, y), M_y(x, y))$ satisfying $M_x(x, y) M_y(x+1, y) = M_y(x, y) M_x(x, y+1)$ with non-zero determinants. Every cocycle is verified in `Q[x, y]` inside `verify_cmf_trajectory_pcf`.

1. **Dense 2x2 Gauss ${}_2F_1(1, x; x+y; z)$ Contiguous CMF** for $z \in \{-1, -1/2, 1/2, -1/3, 1/3, 1/4, -2\}$:
   $$M_x(x, y) = \begin{pmatrix} x & -x \\ -(1-z)y & y + zx \end{pmatrix}, \qquad M_y(x, y) = \begin{pmatrix} zy - (1-z)x & x \\ (1-z)y & -(1-z)y \end{pmatrix}.$$
2. **Dense $SL_2(\mathbb{Z})$-Conjugated Euler–Beta CMF** (`r_x = -2, r_y = 3` and `r_x = 3, r_y = -2`), conjugated by $C = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$.
3. **Dense $SL_2(\mathbb{Z})$-Conjugated $\zeta(2)$ WZ CMF**, built from the Wilf–Zeilberger pair $F(x, y) = \frac{x!(y-1)!}{y(x+y)!}$, $G(x, y) = \frac{x!(y-1)!}{(x+1)(x+y)!}$ and conjugated by $C = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix}$.
4. **Dense Non-Split 3x3 CMF Lifts (`10A-25-3D`..`10A-31-3D`)**:
   - Constructed by extending verified 2x2 CMFs with the exact 1x1 determinant cocycle $(d_x, d_y) = (\det M_x, \det M_y)$ and non-zero coupling blocks (`c0(n) != 0`, `c1(n) != 0`), then conjugating by unimodular $C_3 \in SL_3(\mathbb{Z})$.
   - Covers both `BlockReduction3::UpperTriangular` (`4` families) and `BlockReduction3::LowerTriangular` (`3` families).

### 3.2 Verified 2x2 Trajectory PCFs (`24` Families, All `EvidenceLevel::Proved`)

For `EqualsEulerSeries`, the PCF is $b_0 = 0$, $a_1 = u(1)$, $b_1 = v(1)$, $a(n) = -u(n) v(n-1)$, $b(n) = v(n) + u(n)$ for $n \ge 2$. For `MobiusToAnchor` (`10A-03`, `10A-08`), the trajectory PCF is proved via `MatrixGauge` to equal $1 + \text{anchor\_pcf}$ (`b0 = 1`, $a(n) = 4 a_{\text{anc}}(n)$, $b(n) = 2 b_{\text{anc}}(n)$). PSLQ closed-form identifications carry `EvidenceLevel::Numeric` only (`StandardBasis200`, `640` bits).

| ID | CMF | Base `(x0, y0)` | Slope `(dx, dy)` | Limit Proof (`Proved`) | Certified `rho` | Euler `u(n)` | Euler `v(n)` | PSLQ Closed Form (`Numeric`, SNR) |
|---|---|---|---|---|---|---|---|---|
| `10A-01` | `gauss2f1_zm1` | `(2, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/10` | `10n^3 + 3n^2 - 4n` | `135n^3 + 108n^2 + 3n - 6` | `-1 + (3/2)*ln(2)` (`639` b) |
| `10A-02` | `gauss2f1_zm1` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/10` | `10n^3 + 19n^2 + 7n` | `135n^3 + 324n^2 + 228n + 48` | `(17/7) - (24/7)*ln(2)` (`640` b) |
| `10A-03` | `gauss2f1_zm1` | `(3/2, 1)` | `(1, 2)` | `MobiusToAnchor` | `1/16` | `-56n^3 + 64n^2 + 30n` | `1512n^3 - 972n^2 - 42n + 27` | `(3/5) + (3/20)*pi` (`640` b) |
| `10A-04` | `gauss2f1_zm1` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/10` | `80n^3 + 32n^2 - 36n` | `1080n^3 + 972n^2 + 42n - 15` | — (outside 14-const basis) |
| `10A-05` | `gauss2f1_zm1_2` | `(2, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/50` | `80n^3 + 18n^2 - 29n` | `6480n^3 + 4698n^2 - 342n - 396` | — ($\ln(3/2)$ family) |
| `10A-06` | `gauss2f1_zm1_2` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/50` | `40n^3 + 74n^2 + 27n` | `3240n^3 + 7614n^2 + 5148n + 1008` | — ($\ln(3/2)$ family) |
| `10A-07` | `gauss2f1_zm1_2` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/50` | `80n^3 + 28n^2 - 34n` | `6480n^3 + 5508n^2 - 72n - 135` | — ($\arctan(1/\sqrt{2})$ family) |
| `10A-08` | `gauss2f1_zp1_2` | `(2, 2)` | `(2, 1)` | `MobiusToAnchor` | `1/16` | `-56n^3 - 6n^2 + 17n` | `1512n^3 + 918n^2 - 258n - 132` | `(24/17)*ln(2)` (`635` b) |
| `10A-09` | `gauss2f1_zp1_2` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/16` | `-28n^3 - 52n^2 - 19n` | `756n^3 + 1782n^2 + 1212n + 240` | `-(67/19) + (96/19)*ln(2)` (`635` b) |
| `10A-10` | `gauss2f1_zp1_2` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/16` | `-28n^3 - 10n^2 + 12n` | `756n^3 + 648n^2 - 3n - 15` | `-1 + (5/16)*pi` (`637` b) |
| `10A-11` | `gauss2f1_zm1_3` | `(2, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/200` | `88n^3 + 18n^2 - 31n` | `21384n^3 + 15066n^2 - 1566n - 1404` | — ($\ln(4/3)$ family) |
| `10A-12` | `gauss2f1_zm1_3` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/100` | `88n^3 + 162n^2 + 59n` | `21384n^3 + 50058n^2 + 33588n + 6480` | — ($\ln(4/3)$ family) |
| `10A-13` | `gauss2f1_zm1_3` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/200` | `176n^3 + 60n^2 - 74n` | `42768n^3 + 35964n^2 - 864n - 945` | — ($\pi/\sqrt{3}$ family) |
| `10A-14` | `gauss2f1_zp1_3` | `(2, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/100` | `-70n^3 - 9n^2 + 22n` | `8505n^3 + 5346n^2 - 1269n - 702` | — ($\ln(3/2)$ family) |
| `10A-15` | `gauss2f1_zp1_3` | `(1/2, 1)` | `(1, 2)` | `EqualsEulerSeries` | `1/50` | `40n^3 - 56n^2 - 6n` | `3240n^3 - 2916n^2 - 90n + 81` | — ($\operatorname{atanh}(1/\sqrt{3})$ family) |
| `10A-16` | `gauss2f1_zp1_3` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/100` | `-560n^3 - 192n^2 + 236n` | `68040n^3 + 57348n^2 - 1242n - 1485` | — ($\operatorname{atanh}(1/\sqrt{3})$ family) |
| `10A-17` | `gauss2f1_zp1_4` | `(2, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/200` | `-260n^3 - 36n^2 + 83n` | `84240n^3 + 53784n^2 - 11736n - 6768` | — ($\ln(4/3)$ family) |
| `10A-18` | `gauss2f1_zp1_4` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/200` | `-130n^3 - 239n^2 - 87n` | `42120n^3 + 98496n^2 + 65952n + 12672` | — ($\ln(4/3)$ family) |
| `10A-19` | `gauss2f1_zp1_4` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/200` | `-260n^3 - 88n^2 + 109n` | `84240n^3 + 70632n^2 - 1908n - 1890` | — ($\ln 3$ family) |
| `10A-20` | `gauss2f1_zm2` | `(2, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/2` | `224n^3 + 144n^2 - 128n` | `567n^3 + 648n^2 + 207n + 18` | — ($\ln 3$ family) |
| `10A-21` | `gauss2f1_zm2` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/2` | `224n^3 + 496n^2 + 192n` | `567n^3 + 1539n^2 + 1314n + 360` | — ($\ln 3$ family) |
| `10A-22` | `gauss2f1_zm2` | `(2, 3/2)` | `(2, 1)` | `EqualsEulerSeries` | `1/2` | `1792n^3 + 1280n^2 - 1088n` | `4536n^3 + 5508n^2 + 1602n + 135` | — ($\arctan(\sqrt{2})$ family) |
| `10A-23` | `beta_cmf_m2_3` | `(3, 2)` | `(2, 1)` | `EqualsEulerSeries` | `1/50` | `10n^3 + 31n^2 + 24n` | `810n^3 + 2916n^2 + 3258n + 1080` | — (Euler–Beta `(r_x=-2, r_y=3)`) |
| `10A-24` | `zeta2_wz_dense` | `(1, 2)` | `(1, 1)` | `EqualsEulerSeries` | `1/4` | `n^2` | `4n^2 + 6n + 2` | `-1 + (1/9)*pi^2` (`636` b) |

### 3.3 Verified Dense Non-Split 3x3 CMF Trajectory Lifts (`7` Families, All `EvidenceLevel::Proved`)

| ID | Base 2x2 Trajectory | Slope `(dx, dy)` | Block Form (`BlockReduction3`) | Coupling `c0(n), c1(n)` Non-Zero | Certified `rho` | Mutations Rejected |
|---|---|---|---|---|---|---:|
| `10A-25-3D` | `gauss2f1_zm1` at `(2, 2)` | `(2, 1)` | `UpperTriangular` | Yes (`c0 = -d(n)`, `c1 = 1`) | `1/10` | `6 / 6` |
| `10A-26-3D` | `gauss2f1_zm1` at `(2, 3/2)` | `(2, 1)` | `LowerTriangular` | Yes (`c0 = d(n)`, `c1 = -a(n)`) | `1/10` | `6 / 6` |
| `10A-27-3D` | `gauss2f1_zm1_2` at `(2, 2)` | `(2, 1)` | `UpperTriangular` | Yes (`c0 = -d(n)`, `c1 = 1`) | `1/50` | `6 / 6` |
| `10A-28-3D` | `gauss2f1_zp1_2` at `(2, 3/2)` | `(2, 1)` | `LowerTriangular` | Yes (`c0 = d(n)`, `c1 = -a(n)`) | `1/16` | `6 / 6` |
| `10A-29-3D` | `gauss2f1_zp1_4` at `(2, 2)` | `(2, 1)` | `UpperTriangular` | Yes (`c0 = -d(n)`, `c1 = 1`) | `1/200` | `6 / 6` |
| `10A-30-3D` | `beta_cmf_m2_3` at `(3, 2)` | `(2, 1)` | `LowerTriangular` | Yes (`c0 = d(n)`, `c1 = -a(n)`) | `1/50` | `6 / 6` |
| `10A-31-3D` | `zeta2_wz_dense` at `(1, 2)` | `(1, 1)` | `UpperTriangular` | Yes (`c0 = -d(n)`, `c1 = 1`) | `1/4` | `6 / 6` |

---

## 4. Lane 10B — Non-Bauer-Muir 2x2 Coboundary Accelerators (`9` `Proved`, `54/54` Mutations Rejected)

Every family in Lane 10B is independently verified by `verify_coboundary_parametric_pcf` over all real $p \ge p_{\min}$ (`EvidenceLevel::Proved`) with `report.is_non_bauer_muir == true`, non-zero lower-left gauge entry `U[1][0](n, p) != 0`, `stride in {2, 3}`, and a strictly reduced certified parametric convergence rate `target_rho < anchor_rho`.

### 4.1 Exact Non-Bauer-Muir Coboundary Constructions

1. **Stride-3 Lower-Triangular Coboundary (`stride = 3`, `shift = 0`, `n0 = 2`, `U[1][0] = b(3n - 4, p)`)**:
   - $U(n, p) = \begin{pmatrix} u_{00}(n, p) & 0 \\ b(3n - 4, p) & a(3n - 3, p)\, a(3n - 4, p)\, u_{00}(n - 1, p) \end{pmatrix}$, where $u_{00}(n, p) = b(3n - 3, p)\, b(3n - 4, p) + a(3n - 3, p)$.
   - Exact coboundary: $U(n + 1, p)\, L_{\text{new}}(n, p) = u_{00}(n + 1, p)\, L_{\text{old}}^{(3)}(n, p)\, U(n, p)$ with $H(p) = I_2$.
   - Preserves positivity of $a_{\text{new}}(n, p)$ and $b_{\text{new}}(n, p)$ for alternating Euler anchors, delivering cubic rate acceleration ($\rho_{\text{target}} \approx \rho_{\text{anchor}}^3$).
2. **Reduced Stride-2 Rational-$U$ Lower-Triangular Coboundary (`stride = 2`, `shift = 0`, `n0 = 2`, `u_denom = Some(s)`, `U[1][0] = s`)**:
   - $U(n, p) = \begin{pmatrix} s\, b(p) & 0 \\ s & -a(p) \end{pmatrix}$, $u_{\text{denom}} = s$, $\lambda_{\text{new}} = s$, $\lambda_{\text{old}} = 1$.
   - Target coefficients: $B_{\text{new}}(p) = (b(p)^2 + 2 a(p))/s$, $A_{\text{new}}(p) = -a(p)^2/s^2$, satisfying exact `WorpitzkyPringsheim` convergence and `ParametricRateCert` over all real $p \ge 2$.

### 4.2 Complete Catalog of Verified Lane 10B Families (`9` Families, All `EvidenceLevel::Proved`)

| ID | Anchor Function | Domain | Mechanism | `stride` | `U[1][0](n, p)` | `u_denom` | Anchor `rho` | Target `rho` | `deg_n(a, b)` | Mutations Rejected |
|---|---|---|---|---:|---|---|---|---|---|---:|
| `10B-01` | $p \ln(1 + 1/p)$ | $p \ge 3$ | `Stride3_LowerTriangular` | `3` | `3np - 3n - 3p + 4` | `None` | `7/8` | **`1/16`** | `(10, 5)` | `6 / 6` |
| `10B-02` | $3p \ln(1 + 1/(3p))$ | $p \ge 2$ | `Stride3_LowerTriangular` | `3` | `9np - 3n - 9p + 4` | `None` | `3/10` | **`1/128`** | `(10, 5)` | `6 / 6` |
| `10B-03` | ${}_1F_1(1; 3; -1/p)$ | $p \ge 2$ | `Stride3_LowerTriangular` | `3` | `3np - 2p - 1` | `None` | `1/6` | **`1/2048`** | `(7, 5)` | `6 / 6` |
| `10B-04` | ${}_1F_1(1; 4; -1/p)$ | $p \ge 2$ | `Stride3_LowerTriangular` | `3` | `3np - p - 1` | `None` | `1/8` | **`1/4096`** | `(7, 5)` | `6 / 6` |
| `10B-05` | $1 / (1 + 2/(2p + 3))$ | $p \ge 2$ | `Stride2_LowerTriangular_RationalU` | `2` | `5` | `Some(5)` | `2/3` | **`1/10`** | `(0, 0)` | `6 / 6` |
| `10B-06` | $1 / (1 + 2/(2p + 3))$ | $p \ge 2$ | `Stride3_LowerTriangular` | `3` | `2p + 1` | `None` | `2/3` | **`1/32`** | `(0, 0)` | `6 / 6` |
| `10B-07` | $1 / (1 + 2/(3p + 2))$ | $p \ge 2$ | `Stride2_LowerTriangular_RationalU` | `2` | `5` | `Some(5)` | `1/2` | **`1/12`** | `(0, 0)` | `6 / 6` |
| `10B-08` | $1 / (1 + 2/(3p + 2))$ | $p \ge 2$ | `Stride3_LowerTriangular` | `3` | `3p` | `None` | `1/2` | **`1/48`** | `(0, 0)` | `6 / 6` |
| `10B-09` | $1 / (1 + 1/(p^2 + 1))$ | $p \ge 2$ | `Stride2_LowerTriangular_RationalU` | `2` | `2` | `Some(2)` | `2/5` | **`1/24`** | `(0, 0)` | `6 / 6` |

---

## 5. Lane 10C — Pure-Rust Irrationality-Measure Families (`40` Verified: `27` `Proved` + `13` `Checked`, `240/240` Mutations Rejected)

Every certificate is verified in exact `BigRational` and `UniPoly` arithmetic by `verify_pcf_irrationality`. Evidence levels are strictly separated:
- **`EvidenceLevel::Proved`**: `IntegralityCert::PolyDivisibility` verifies $g(n) \mid b(n)$ and $g(n) g(n-1) \mid a(n)$ in $\mathbb{Z}[n]$ for all $n \ge n_0$.
- **`EvidenceLevel::Checked`**: `IntegralityCert::AperyLcmCleared` verifies $g(n-1) \mid a(n)$ in $\mathbb{Z}[n]$, exact `BigInt` LCM-cleared integrality up to `check_depth = 24`, Hanson's $d_n \le 3^n$ bound (`lcm_base = 3`), and all-$n$ polynomial error/growth bounds.

### 5.1 Sublane 10C-1: `PolyDivisibility` with Sharp Certified $\mu \le 1 + p/q$ (`12` Families, `EvidenceLevel::Proved`)

Each family uses a non-trivial positive normalization polynomial $g(n) \in \{n, 2n+1, n^2+1\}$ with $a(n) = A \, g(n) g(n-1)$ and $b(n) = B \, g(n)$, certified by `TailContraction` and the exact log-free power bound $C_Q^q \, C_{\text{err}}^p < 1$.

| ID | Target Constant | `g(n)` | `a(n)` | `b(n)` | `C_err` | `C_Q` | Certified $\mu \le 1 + p/q$ | Decimal $\mu$ | Evidence |
|---|---|---|---|---|---|---|---|---:|---|
| `10C-01` | $\sqrt{2} - 1$ | `n` | `n^2 - n` | `2n` | `1/2` | `498/199` | **`93/40`** | `2.3250` | `proved` |
| `10C-02` | $(\sqrt{13} - 3)/2$ | `2n + 1` | `4n^2 - 1` | `6n + 3` | `1/3` | `997/299` | **`21/10`** | `2.1000` | `proved` |
| `10C-03` | $\sqrt{5} - 2$ | `n^2 + 1` | `n^4 - 2n^3 + 3n^2 - 2n + 2` | `4n^2 + 4` | `1/4` | `1696/399` | **`41/20`** | `2.0500` | `proved` |
| `10C-04` | $(\sqrt{29} - 5)/2$ | `n` | `n^2 - n` | `5n` | `1/5` | `2595/499` | **`81/40`** | `2.0250` | `proved` |
| `10C-05` | $\sqrt{10} - 3$ | `2n + 1` | `4n^2 - 1` | `12n + 6` | `1/6` | `3694/599` | **`101/50`** | `2.0200` | `proved` |
| `10C-06` | $\sqrt{17} - 4$ | `n^2 + 1` | `n^4 - 2n^3 + 3n^2 - 2n + 2` | `8n^2 + 8` | `1/8` | `6492/799` | **`201/100`** | **`2.0100`** | `proved` |
| `10C-07` | $\sqrt{26} - 5$ | `n` | `n^2 - n` | `10n` | `1/10` | `10090/999` | **`201/100`** | **`2.0100`** | `proved` |
| `10C-08` | $\sqrt{6} - 2$ | `2n + 1` | `8n^2 - 2` | `8n + 4` | `1/2` | `1796/399` | **`127/40`** | `3.1750` | `proved` |
| `10C-09` | $(3 - \sqrt{5})/2$ | `n` | `-n^2 + n` | `3n` | `125/327` | `1106/327` | **`227/100`** | `2.2700` | `proved` |
| `10C-10` | $2 - \sqrt{3}$ | `2n + 1` | `-4n^2 + 1` | `8n + 4` | `100/373` | `1592/373` | **`211/100`** | `2.1100` | `proved` |
| `10C-11` | $3 - 2\sqrt{2}$ | `n^2 + 1` | `-n^4 + 2n^3 - 3n^2 + 2n - 2` | `6n^2 + 6` | `500/2913` | `17978/2913` | **`51/25`** | `2.0400` | `proved` |
| `10C-12` | $4 - \sqrt{15}$ | `n` | `-n^2 + n` | `8n` | `100/787` | `6396/787` | **`101/50`** | `2.0200` | `proved` |

### 5.2 Sublane 10C-2: `PolyDivisibility` Transcendental Irrationality Proofs (`15` Families, `EvidenceLevel::Proved`)

Each family proves exact irrationality of its limit via `PolyDivisibility` and `TailBoundDecay` (`C_err < 1`, `measure: None` because $\deg(\hat{b}) = 1$ gives super-exponential growth).

| ID | Target Constant | `g(n)` | `a(n)` | `b(n)` | Certified `C_err` | Evidence |
|---|---|---|---|---|---|---|
| `10C-13` | $\tanh(3/5)$ [equiv $e^{6/5}$] | `n` | `9n^2 - 9n` | `10n^2 - 5n` | `1/8` | `proved` |
| `10C-14` | $\tanh(1/3)$ [equiv $e^{2/3}$] | `2n + 1` | `4n^2 - 1` | `12n^2 - 3` | `1/64` | `proved` |
| `10C-15` | $\tanh(2/3)$ [equiv $e^{4/3}$] | `n` | `4n^2 - 4n` | `6n^2 - 3n` | `1/16` | `proved` |
| `10C-16` | $\tanh(1/4)$ [equiv $e^{1/2}$] | `2n + 1` | `4n^2 - 1` | `16n^2 - 4` | `1/64` | `proved` |
| `10C-17` | $\tanh(3/4)$ [equiv $e^{3/2}$] | `n` | `9n^2 - 9n` | `8n^2 - 4n` | `1/8` | `proved` |
| `10C-18` | $\tanh(2/5)$ [equiv $e^{4/5}$] | `2n + 1` | `16n^2 - 4` | `20n^2 - 5` | `1/32` | `proved` |
| `10C-19` | $\tan(1)$ | `n` | `-n^2 + n` | `2n^2 - n` | `1/16` | `proved` |
| `10C-20` | $\tan(1/2)$ | `2n + 1` | `-4n^2 + 1` | `8n^2 - 2` | `1/32` | `proved` |
| `10C-21` | $\tan(1/3)$ | `n` | `-n^2 + n` | `6n^2 - 3n` | `1/64` | `proved` |
| `10C-22` | $\tan(2/3)$ | `2n + 1` | `-16n^2 + 4` | `12n^2 - 3` | `1/16` | `proved` |
| `10C-23` | $\tan(1/4)$ | `n` | `-n^2 + n` | `8n^2 - 4n` | `1/64` | `proved` |
| `10C-24` | $I_1(1)/I_0(1)$ | `n` | `n^2 - n` | `2n^2` | `1/16` | `proved` |
| `10C-25` | $I_1(2/3)/I_0(2/3)$ | `n` | `n^2 - n` | `3n^2` | `1/32` | `proved` |
| `10C-26` | $J_1(2)/J_0(2)$ | `2n + 1` | `-4n^2 + 1` | `2n^2 + n` | `1/8` | `proved` |
| `10C-27` | $J_1(1)/J_0(1)$ | `n` | `-n^2 + n` | `2n^2` | `1/16` | `proved` |

### 5.3 Sublane 10C-3: `AperyLcmCleared` Transcendental Effective Irrationality Measures (`13` Families, `EvidenceLevel::Checked`)

All 13 families use `g(n) = n`, `lcm_power = 1`, `lcm_base = 3`, `prefix_denom = 1`, and `check_depth = 24`. The case $m = 3$ ($\ln 2$) is excluded because it matches `TrackBRegistry` (`DLMF 4.25.4`).

| ID | Target Constant | `a(n)` | `b(n)` | `C_err` | `C_Q` | Certified $\mu \le 1 + p/q$ | Decimal $\mu$ | Evidence |
|---|---|---|---|---|---|---|---:|---|
| `10C-28` | $\ln(3/2) = 2\operatorname{atanh}(1/5)$ | `-(n - 1)^2` | `10n - 5` | `63/200` | `152/5` | **`99/25`** | `3.9600` | `checked` |
| `10C-29` | $\ln(4/3) = 2\operatorname{atanh}(1/7)$ | `-(n - 1)^2` | `14n - 7` | `9/40` | `423/10` | **`88/25`** | `3.5200` | `checked` |
| `10C-30` | $\ln(5/4) = 2\operatorname{atanh}(1/9)$ | `-(n - 1)^2` | `18n - 9` | `9/50` | `217/4` | **`333/100`** | `3.3300` | `checked` |
| `10C-31` | $\ln(6/5) = 2\operatorname{atanh}(1/11)$ | `-(n - 1)^2` | `22n - 11` | `29/200` | `331/5` | **`127/40`** | `3.1750` | `checked` |
| `10C-32` | $\ln(8/7) = 2\operatorname{atanh}(1/15)$ | `-(n - 1)^2` | `30n - 15` | `11/100` | `451/5` | **`76/25`** | `3.0400` | `checked` |
| `10C-33` | $\ln(11/10) = 2\operatorname{atanh}(1/21)$ | `-(n - 1)^2` | `42n - 21` | `2/25` | `2523/20` | **`35/12`** | **`2.9167`** | `checked` |
| `10C-34` | $\arctan(1/4)$ | `4(n - 1)^2` | `16n - 8` | `151/200` | `977/20` | **`119/8`** | `14.8750` | `checked` |
| `10C-35` | $\arctan(1/5)$ | `4(n - 1)^2` | `20n - 10` | `121/200` | `607/10` | **`147/16`** | `9.1875` | `checked` |
| `10C-36` | $\arctan(1/6)$ | `4(n - 1)^2` | `24n - 12` | `101/200` | `363/5` | **`291/40`** | `7.2750` | `checked` |
| `10C-37` | $\arctan(1/8)$ | `4(n - 1)^2` | `32n - 16` | `19/50` | `1929/20` | **`229/40`** | `5.7250` | `checked` |
| `10C-38` | $\arctan(1/10)$ | `4(n - 1)^2` | `40n - 20` | `61/200` | `602/5` | **`126/25`** | `5.0400` | `checked` |
| `10C-39` | $\arctan(1/12)$ | `4(n - 1)^2` | `48n - 24` | `51/200` | `2887/20` | **`116/25`** | `4.6400` | `checked` |
| `10C-40` | $\arctan(1/16)$ | `4(n - 1)^2` | `64n - 32` | `39/200` | `769/4` | **`211/50`** | **`4.2200`** | `checked` |

---

## 6. Negative Mutation Audits (`480 / 480` Rejected, `100%`)

Every single one of the `80` discovered families passed `6` targeted adversarial mutations (`>= 5` required per family), with `0` false acceptances:

| Lane | Families | Mutations per Family | Targeted Adversarial Mutations | Rejected | Rejection Rate |
|---|---:|---:|---|---:|---:|
| **Lane 10A** (`CmfTrajectoryPcfCert`) | `31` | `6` | (1) Perturbed cocycle `mx[0][1] + 1`; (2) `pcf.a + 1`; (3) `pcf.b + 1`; (4) singular/zeroed `W[0][0]`; (5) overly aggressive `tail_bound.rho = 1/10^9`; (6) perturbed `limit_proof` (`u + 1` or Möbius `alpha + 1`) | **`186`** | **`100%`** |
| **Lane 10B** (`CoboundaryParametricPcfCert`) | `9` | `6` | (1) `target.a + 1`; (2) `target.b + 1`; (3) singular `U[1][1] = 0`; (4) perturbed Möbius `H[0][0] + 1`; (5) overly tight `rate_cert.rho / 1000`; (6) boundary pole `u_denom = p - p_min` | **`54`** | **`100%`** |
| **Lane 10C** (`PcfIrrationalityCert`) | `40` | `6` | (1) `pcf.a + 1`; (2) `pcf.b + 1`; (3) broken normalization `g(n)` (vanishing factor or `+1`); (4) invalid `c_err = 1`; (5) broken measure (`p=1, q=200`) or prefix pole `a1 = 0`; (6) `lcm_base = 5/2 < 3` or injected tail pole `(n - n0)` in `a(n)` | **`240`** | **`100%`** |
| **Total** | **`80`** | **`6`** | — | **`480 / 480`** | **`100%`** |
