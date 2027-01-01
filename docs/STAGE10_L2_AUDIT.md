# Stage 10 L2 Full-Text arXiv and OEIS Literature Audit

Audit date: `2027-01-01` (UTC).
Scope: Independent L2 literature audit of all `80` Stage 10 Track B families across Lanes 10A (`31` CMF trajectory rays), 10B (`9` non-Bauer-Muir 2x2 coboundary accelerators), and 10C (`40` pure-Rust irrationality-measure families) from:
- [TRACK_B_STAGE10_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_B_STAGE10_DISCOVERIES.md)

Cumulative baseline: [STAGE9_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE9_L2_AUDIT.md) (`5` arXiv/OEIS-screened Track B families: `3` unqualified — `6C-1/4A`, `6C-2/4B-1`, `6C-3/4B-4` — plus `2` corpus-qualified — `FC-MS`, awaiting full-text inspection of Wang–Li–Xu (2022) *IJPAM* 53(4):849–864, and `6A-2/6A-3`, awaiting full-text inspection of Li & Chu *Demonstr. Math.*).

This report strictly separates `EvidenceLevel` (`proved`, `checked`, `numeric`) from `L-Level` (`L2-Confirmed`, `L1-Only`, `Known` / `Known-Equivalent`). All `9` arXiv identifiers in Section 3 were downloaded and extracted from `https://arxiv.org/e-print/<id>` on `2027-01-01` and inspected in full LaTeX source. All OEIS checks in Section 4 were queried live from `https://oeis.org/search?fmt=json&q=...` on `2027-01-01`. No Rust source files were modified.

---

## 1. Definitions of L-Levels

- **L2-Confirmed**: Requires **both** `EvidenceLevel::Proved` **and** full-text arXiv + live OEIS audit confirming no exact match, equivalence transformation, contraction, or elementary telescoping reduction in the audited literature. (`Checked` and `Numeric`-only results cannot be `L2-Confirmed`.)
- **L1-Only**: Passes `EvidenceLevel::Proved` and shows no match in our reachable screen, but one or more key primary sources could not be inspected in full text.
- **Known** / **Known-Equivalent**: Exact match, equivalence transformation (`g(n)` scaling), classical contraction (stride-2 or stride-3), Euler series rewrite of a classical hypergeometric series, or direct specialization of a classical continued fraction in the audited literature. Zero novelty credit is assigned.

---

## 2. Executive Count of Stage 10 and Cumulative L2-Confirmed Families

- **New Stage 10 `L2-Confirmed` families: `0`.**
- **Stage 10 `L1-Only` families: `0`.**
- **Stage 10 `Known` / `Known-Equivalent` families: `80` (`67` `Known-Equivalent` + `13` `Known`, `0` novelty credit):**
  - **Lane 10A (`31` families, all `EvidenceLevel::Proved`):** `31` `Known-Equivalent` (`22` Gauss ${}_2F_1$ Euler transforms / Möbius shifts + `1` Euler–Beta Euler transform + `1` classical $\zeta(2)$ Euler transform + `7` reducible $SL_3(\mathbb{Z})$-conjugated upper/lower-triangular determinant lifts sharing the underlying 2x2 trajectory PCF).
  - **Lane 10B (`9` families, all `EvidenceLevel::Proved`):** `9` `Known-Equivalent` (`4` classical 3-contractions of Gauss/Euler `log(1+z)` and ${}_1F_1(1; c; -1/p)$ continued fractions + `5` classical 2-contractions and 3-contractions of 1-periodic rational continued fractions).
  - **Lane 10C (`40` families: `27` `Proved`, `13` `Checked`):** `27` `Known-Equivalent` (`12` equivalence transforms of 1-periodic quadratic-irrational continued fractions + `15` equivalence transforms of Lambert `tanh`/`tan` and classical Bessel $I_1/I_0, J_1/J_0$ continued fractions) + `13` `Known` (`6` Gauss $\ln\frac{m+1}{m-1}$ + `7` Gauss/Lambert $\arctan(1/k)$, all `EvidenceLevel::Checked`).
- **Cumulative arXiv/OEIS-screened (`L2-Confirmed`) families across Stages 8–10: `5`** (unchanged from Stage 9: `3` unqualified — `6C-1/4A`, `6C-2/4B-1`, `6C-3/4B-4` — plus `2` corpus-qualified — `FC-MS` and `6A-2/6A-3`).

> **Engineering vs. Discovery Distinction**: Stage 10 achieved a substantial *trusted-kernel* milestone (`480 / 480` negative mutations rejected at `100%` by pure-Rust zero-C verifiers for 2x2/3x3 CMF cocycles, all-real-$p$ coboundaries, and exact irrationality-measure proofs). However, every one of the `80` mathematical families emitted by the current search templates reduces algebraically to classical continued fractions, Euler series rewrites, equivalence transformations, or contractions.

---

## 3. Verified Full-Text arXiv Corpus (`9` unique e-prints, `http=200`)

| arXiv ID | Extracted `.tex` File(s) | Size (bytes) | Lanes | Key Audit Finding |
|---|---|---:|---|---|
| `2607.06581` | `cohenconstants.tex`, `cohenfunctions.tex`, `cohenbasic.tex`, `cohenhyper.tex`, `cohenspeed.tex` | 1,039,544 (main) | 10A, 10B, 10C | **Henri Cohen**, *Continued Fractions of Polynomial Type: Theory and Encyclopedic Dictionary*. Exact classical formulas: `cohenbasic.tex:90–104` (even/odd contractions), `cohenfunctions.tex:658,680` ($\log(1+z)$), `cohenfunctions.tex:760` ($\log\frac{1+x}{1-x}$ — exact match to `10C-28..33` and complex match to `10C-34..40`), `cohenfunctions.tex:1313,1877` ($\tanh(z)$ / $\tan(z)$ — exact match to `10C-13..23`), `cohenfunctions.tex:9027–9060` (`\ref{6.22.1}` $I_{\nu+1}/I_\nu$ and $J_{\nu+1}/J_\nu$ — exact match to `10C-24..27`). |
| `2409.06086` | `CFfile2.tex` | 394,979 | 10A, 10B, 10C | **Henri Cohen**, *A Database of Continued Fractions of Polynomial Type*. Earlier database edition covering the same classical `log`, `tanh`, `tan`, Bessel, and hypergeometric families. |
| `2308.11829` | `main.tex`, `appendix.tex` | 137,053 | 10A | **Elimelech, David, De la Cruz Mengual, et al.**, *Algorithm-assisted discovery of an intrinsic order among mathematical constants* (*PNAS*). Introduces CMFs and diagonal/ray trajectories unifying classical Euler and Gauss ${}_2F_1$ continued fractions (incl. $\zeta(2)$ and $\zeta(3)$). |
| `2303.09318` | `conservative_matrix_field.tex` | 130,874 | 10A | **Ofir David**, *The conservative matrix field*. Formalizes polynomial-matrix cocycles, gauge equivalences, and trajectory-induced PCFs. |
| `2308.02567` | `euler_continued_fractions.tex` | 102,180 | 10A | **Ofir David**, *On Euler polynomial continued fractions*. Establishes the equivalence between Euler continued fractions and series (`u(n)`, `v(n)`), hypergeometric links, and coboundary structure. |
| `2406.01295` | `main.tex` | 19,898 | 10B | **Tomasz Stachowiak**, *Irrational Acceleration of a Continued Fraction of $\pi$*. Studies iterated Bauer–Muir acceleration with algebraic coefficients; distinct from Lane 10B's rational 2- and 3-contractions. |
| `1812.08251` | `main.tex` | 41,661 | 10B | **D. Bowman & J. Mc Laughlin**, *Polynomial Continued Fractions*. Polynomial CF structure and transformations. |
| `1906.11991` | `main.tex` | 59,399 | 10B | **J. Lee, J. Mc Laughlin & J. Sohn**, *Applications of the Heine and Bauer-Muir transformations to Rogers-Ramanujan type continued fractions*. Bauer–Muir framework. |
| `math/0402462` | `main.tex` | 47,676 | 10B, 10C | **J. Mc Laughlin & N. J. Wyshinski**, *Real Numbers With Polynomial Continued Fraction Expansions*. Infinite families of PCFs via Bauer–Muir and equivalence transformations. |

---

## 4. Live OEIS Queries Executed (`2027-01-01`)

| Family / ID | Sequence Query | OEIS Hits | Classical Identification |
|---|---|---:|---|
| `10A-24` $v(n)$ | `12,30,56,90,132,182` | `3` | `A002939` ($a(n) = 2n(2n-1)$); `A118239`. |
| `10A-24` denom | `2,24,180,1120,6300` | `1` | `A002736` ($a(n) = n^2 \binom{2n}{n}$). Confirms `10A-24` is Euler's CF for $2 \sum_{m \ge 2} \frac{1}{m^2 \binom{2m}{m}} = \frac{\pi^2}{9} - 1$. |
| `10A-24` $|a(n)|$ | `48,270,896,2250` ($n=2..5$) | `0` | Derived product $u(n) v(n-1) = 2n^3(2n-1)$ of `10A-24`'s Euler rewrite. |
| `10A-01` $u(n)$ | `9,84,285,672` ($n=1..4$) | `0` | Derived telescoping Euler numerator $n(2n-1)(5n+4)$. |
| `10B-01` $U_{10}(n, 3)$ | `4,10,16,22,28,34` | `10` | `A016957` ($a(n) = 6n+4$). |
| `10C-01` $a(n)$ | `2,6,12,20,30,42` | `10` | `A002378` (pronic numbers $n(n+1)$), from equivalence scaling $g(n) = n$. |
| `10C-19` $b(n)$ | `1,6,15,28,45,66` | `6` | `A000384` (hexagonal numbers $n(2n-1)$), from equivalence scaling $g(n) = n$ of Lambert's $2n-1$. |
| `10C-24` $b(n)$ | `2,8,18,32,50,72` | `5` | `A001105` ($2n^2$), from equivalence scaling $g(n) = n$ of Bessel $2n$. |
| `10C-28` $b(n)$ | `5,15,25,35,45,55` | `10` | `A017329` ($10n+5 = 5(2n+1)$), Gauss $\ln(3/2)$ CF. |

---

## 5. Mathematical Audit by Lane

### 5.1 Lane 10A — 2x2 and 3x3 CMF Trajectory Rays (`31` `Proved`, `31` `Known-Equivalent`)

Exact polynomial factorization in `Q[n]` reveals that **all `23`** families `10A-01..10A-23` share the same telescoping Euler structure
$$u(n) = \alpha\, n(2n + s)(c n + d), \qquad v(n) = \beta\, (3n + r_1)(3n + r_2)(c n + d - c),$$
where the linear factor $2n + s$ takes values in $\{2n \pm 1, 2n \pm 3\}$ (for example, $2n-3$ in `10A-03` and $2n+3$ in `10A-23`, with $3n+r_i$ replaced by $6n+r_i$ for half-integer $y_0$). Because the factor $(c n + d)$ cancels step-by-step against $(c(n+1) + d - c) = (c n + d)$, every single trajectory reduces algebraically to a classical Gauss ${}_2F_1$ / Euler–Beta series evaluated at a rational point (or a Möbius shift `1 + anchor_pcf` thereof).

Representative factored forms (selected high-SNR PSLQ identifications + `10A-23` + `10A-24`):

| ID | CMF & Ray | Exact Factorization of `u(n)` and `v(n)` | Telescoping Factor | Reduction & `L-Level` |
|---|---|---|---|---|
| `10A-01` | `gauss2f1_zm1`, `(2,2)+(2,1)n` | $u = n(2n-1)(5n+4)$, $v = 3(3n+1)(3n+2)(5n-1)$ | $(5n+4)/(5n-1)$ | Euler CF of Gauss ${}_2F_1$ ray; $-1 + \frac{3}{2}\ln 2$ (`numeric`, `639` b). **`Known-Equivalent`**. |
| `10A-02` | `gauss2f1_zm1`, `(3,2)+(2,1)n` | $u = n(2n+1)(5n+7)$, $v = 3(3n+2)(3n+4)(5n+2)$ | $(5n+7)/(5n+2)$ | Euler CF of Gauss ${}_2F_1$ ray; $\frac{17}{7} - \frac{24}{7}\ln 2$ (`numeric`, `640` b). **`Known-Equivalent`**. |
| `10A-03` | `gauss2f1_zm1`, `(3/2,1)+(1,2)n` | $u = -2n(2n-3)(14n+5)$, $v = 3(6n-1)(6n+1)(14n-9)$ | $(14n+5)/(14n-9)$ | `MobiusToAnchor` (`1 + anchor_pcf`); $\frac{3}{5} + \frac{3}{20}\pi$ (`numeric`, `640` b). **`Known-Equivalent`**. |
| `10A-04..07` | `gauss2f1_zm1`, `zm1_2` | All have exact $(cn+d)/(cn+d-c)$ pairs (`c=10, 40, 20, 20`) | Yes (all `4`) | Euler CF of classical Gauss ${}_2F_1$ rays. **`Known-Equivalent`**. |
| `10A-08` | `gauss2f1_zp1_2`, `(2,2)+(2,1)n` | $u = -n(2n-1)(28n+17)$, $v = 6(3n+1)(3n+2)(28n-11)$ | $(28n+17)/(28n-11)$ | `MobiusToAnchor`; $\frac{24}{17}\ln 2$ (`numeric`, `635` b). **`Known-Equivalent`**. |
| `10A-09` | `gauss2f1_zp1_2`, `(3,2)+(2,1)n` | $u = -n(2n+1)(14n+19)$, $v = 6(3n+2)(3n+4)(14n+5)$ | $(14n+19)/(14n+5)$ | Euler CF of Gauss ${}_2F_1$ ray; $-\frac{67}{19} + \frac{96}{19}\ln 2$ (`numeric`, `635` b). **`Known-Equivalent`**. |
| `10A-10` | `gauss2f1_zp1_2`, `(2,3/2)+(2,1)n` | $u = -2n(2n-1)(7n+6)$, $v = 3(6n+1)(6n+5)(7n-1)$ | $(7n+6)/(7n-1)$ | Euler CF of Gauss ${}_2F_1$ ray; $-1 + \frac{5}{16}\pi$ (`numeric`, `637` b). **`Known-Equivalent`**. |
| `10A-11..22` | `gauss2f1_zm1_3`, `zp1_3`, `zp1_4`, `zm2` | All have exact $(cn+d)/(cn+d-c)$ pairs (`c=44,35,10,70,130,65,7,14`) | Yes (all `12`) | Euler CF of classical Gauss ${}_2F_1$ rays (`ln(4/3)`, `ln(3/2)`, `ln 3`, `pi/sqrt(3)`, `atanh(1/sqrt(3))`, `arctan(sqrt(2))`). **`Known-Equivalent`**. |
| `10A-23` | `beta_cmf_m2_3`, `(3,2)+(2,1)n` | $u = n(2n+3)(5n+8)$, $v = 18(3n+4)(3n+5)(5n+3)$ | $(5n+8)/(5n+3)$ | Euler CF of $SL_2(\mathbb{Z})$-conjugated classical Euler–Beta CMF. **`Known-Equivalent`**. |
| `10A-24` | `zeta2_wz_dense`, `(1,2)+(1,1)n` | $u = n^2$, $v = 2(n+1)(2n+1)$ | $\prod \frac{u(k)}{v(k)} = \frac{2}{(n+1)^2 \binom{2n+2}{n+1}}$ | Exact Euler CF of $2 \sum_{m=2}^\infty \frac{1}{m^2 \binom{2m}{m}} = \frac{\pi^2}{9} - 1$ (`A002736`, partial sum matches to 15 digits). **`Known-Equivalent`**. |
| `10A-25-3D..31-3D` | Reducible 3x3 lifts (`7` families) | Determinant-cocycle extension + upper/lower coupling + $C_3 \in SL_3(\mathbb{Z})$ | Same 2x2 PCF & $\rho$ | Verified 3x3 block-triangular reductions of `10A-01, 04, 05, 10, 17, 23, 24`. No new continued fraction. **`Known-Equivalent`**. |

### 5.2 Lane 10B — Non-Bauer-Muir 2x2 Coboundary Accelerators (`9` `Proved`, `9` `Known-Equivalent`)

Although the coboundary gauge matrix $U(n, p)$ has non-zero lower-left entry $U_{10}(n, p) \neq 0$ (and is therefore not a Bauer–Muir transform), both constructions in Section 4.1 of `TRACK_B_STAGE10_DISCOVERIES.md` are **classical continued fraction contractions**:

1. **Stride-3 Lower-Triangular Coboundary (`10B-01, 02, 03, 04, 06, 08`)**: Conjugates the 3-step transfer product $L_{\text{old}}^{(3)}(n, p)$ into companion form using $u_{00}(n, p) = b(3n-3, p) b(3n-4, p) + a(3n-3, p)$. The resulting CF is the classical **3-contraction** (skipping 3 steps of the anchor per step of the new CF), which explains $\rho_{\text{target}} \approx \rho_{\text{anchor}}^3$.
2. **Stride-2 Rational-$U$ Lower-Triangular Coboundary (`10B-05, 07, 09`)**: For a 1-periodic rational anchor with coefficients $(a(p), b(p))$, produces $B_{\text{new}}(p) = (b(p)^2 + 2a(p))/s$ and $A_{\text{new}}(p) = -a(p)^2/s^2$. This is an exact scaling equivalence of the classical **even contraction** formula in Cohen `2607.06581` (`cohenbasic.tex:92–97`).

| IDs | Anchor Function | Contraction Type | Classical Source | `EvidenceLevel` | `L-Level` |
|---|---|---|---|---|---|
| `10B-01`, `10B-02` | $p \ln(1+1/p)$, $3p \ln(1+1/(3p))$ | Classical 3-contraction | Gauss/Euler `log(1+z)` (`2607.06581`, `cohenfunctions.tex:658,680`) | `proved` | **`Known-Equivalent`** |
| `10B-03`, `10B-04` | ${}_1F_1(1; 3; -1/p)$, ${}_1F_1(1; 4; -1/p)$ | Classical 3-contraction | Classical confluent hypergeometric CF | `proved` | **`Known-Equivalent`** |
| `10B-05`, `10B-07`, `10B-09` | 1-periodic rational CFs (`deg_n = (0,0)`) | Classical 2-contraction + scaling $1/s$ | Even contraction (`2607.06581`, `cohenbasic.tex:92–97`) | `proved` | **`Known-Equivalent`** |
| `10B-06`, `10B-08` | 1-periodic rational CFs (`deg_n = (0,0)`) | Classical 3-contraction | Classical 3-contraction of periodic CF | `proved` | **`Known-Equivalent`** |

### 5.3 Lane 10C — Pure-Rust Irrationality-Measure Families (`40` Families: `27` `Known-Equivalent` + `13` `Known`)

| Sublane | IDs (Count) | Structure | Comparison to Literature | `EvidenceLevel` | `L-Level` |
|---|---|---|---|---|---|
| `10C-1` | `10C-01..10C-12` (`12`) | $a(n) = A g(n) g(n-1)$, $b(n) = B g(n)$ with $g(n) \in \{n, 2n+1, n^2+1\}$ | Exact equivalence transforms of 1-periodic quadratic-irrational CFs (e.g., $\sqrt{2}-1 = [0;\overline{2}]$). Certified $\mu \le 2.01..3.175$ is strictly weaker than **Liouville's theorem (1844)** ($\mu(\alpha) = 2$). | `proved` | **`Known-Equivalent`** |
| `10C-2` | `10C-13..10C-18` (`6`) | $\tanh(r/s)$ with $g(n) \in \{n, 2n+1\}$ | Exact equivalence transforms of **Lambert (1761)** (`2607.06581`, `cohenfunctions.tex:1877`). | `proved` | **`Known-Equivalent`** |
| `10C-2` | `10C-19..10C-23` (`5`) | $\tan(r/s)$ with $g(n) \in \{n, 2n+1\}$ | Exact equivalence transforms of **Lambert (1761)** $\tanh(iz)/i$ (`cohenfunctions.tex:1313,1877`). | `proved` | **`Known-Equivalent`** |
| `10C-2` | `10C-24..10C-27` (`4`) | $I_1(z)/I_0(z)$, $J_1(z)/J_0(z)$ with $g(n) \in \{n, 2n+1\}$ | Exact equivalence transforms of classical Bessel CF (`2607.06581`, `cohenfunctions.tex:9045`, `\ref{6.22.1}`). | `proved` | **`Known-Equivalent`** |
| `10C-3` | `10C-28..10C-33` (`6`) | $\ln\frac{m+1}{m-1}$, $a=-(n-1)^2$, $b=m(2n-1)$ ($m \in \{5,7,9,11,15,21\}$) | Exact match to **Gauss** $\log(1+z)$ CF at $z=2/(m-1)$ (`2607.06581`, `cohenfunctions.tex:760`; DLMF 4.39.3 for $2\operatorname{arctanh}(1/m)$). Effective $\mu \le 2.9167..3.9600$ is weaker than Alladi–Robinson / Hata / Rhin–Viola bounds and is `checked` only. | `checked` | **`Known`** |
| `10C-3` | `10C-34..10C-40` (`7`) | $\arctan(1/k)$, $a=4(n-1)^2$, $b=2k(2n-1)$ ($k \in \{4,5,6,8,10,12,16\}$) | Exact complex specialization ($z=2i/(k-i)$) of **Gauss/Lambert** CF (`cohenfunctions.tex:760`; DLMF 4.25.4). Effective $\mu \le 4.2200..14.8750$ is `checked` only. | `checked` | **`Known`** |

---

## 6. Cumulative L2-Confirmed Tally (Stages 8–10)

| Stage | New `L2-Confirmed` | New `L1-Only` | `Known` / `Known-Equivalent` | Cumulative `L2-Confirmed` |
|---|---:|---:|---:|---:|
| Stage 8 baseline | `5` (`3` unqualified + `2` corpus-qualified) | — | — | `5` |
| Stage 9 | `0` | `8` (`4` Track A + `4` Track B) | `27`+ groups (incl. `9A`, `9B`, `6/7` `9C`, `9D-006`, `9D-016`) | `5` |
| Stage 10 (this audit) | **`0`** | **`0`** | **`80`** (`67` `Known-Equivalent` + `13` `Known`) | **`5`** |

---

## 7. Recommendations for Genuine Novelty Beyond Stage 10

1. **Lane 10A**: Filter out Euler continued fractions whose $(u(n), v(n))$ factors telescope to Gauss ${}_2F_1$ or Euler–Beta hypergeometric series, and exclude reducible determinant lifts of 2x2 CMFs. Target **irreducible** 3x3 CMFs or non-telescoping higher-order recurrences (e.g., $\zeta(3)$, $G$, $L(2, \chi_{-3})$, or `9D-019`'s `(2/27)^n` kernel).
2. **Lane 10B**: Filter out exact $k$-contractions (`stride = k`) by comparing $p_{\text{new}}(n)/q_{\text{new}}(n)$ against $p_{\text{old}}(kn)/q_{\text{old}}(kn)$. Only genuine **non-contraction** coboundaries (such as Apéry/Bauer–Muir accelerations or Stachowiak-style irrational accelerations) yield real algorithmic speedups per step.
3. **Lane 10C**: Replace `AperyLcmCleared` (`checked`) with a `proved` all-$n$ `lcm` bound to lift $\ln$/$\arctan$ proofs from `checked` to `proved`, and apply the verifier to **non-classical** irrationality targets rather than equivalence transforms of Lambert/Gauss continued fractions.
