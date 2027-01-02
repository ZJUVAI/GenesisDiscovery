# Consolidated L2 Discovery Registry (Stages 8–12)

Publication date: `2027-01-02` (UTC).
Scope: Master index of all audited Track B and Track A discovery families across Stages 8–12, synthesized from:
- [STAGE8_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE8_L2_AUDIT.md)
- [STAGE9_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE9_L2_AUDIT.md)
- [STAGE10_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE10_L2_AUDIT.md)
- [STAGE11_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE11_L2_AUDIT.md)
- [STAGE12_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE12_L2_AUDIT.md)

This registry keeps `EvidenceLevel` (`proved`, `checked`, `numeric`, `disproved`) strictly separate from literature `L-Level` (`L2-Confirmed`, `L1-Only`, `Known` / `Known-Equivalent`). Every `L2-Confirmed` family is an explicit, pure-Rust-verified instance, symbolic law, or obstruction of a **known general proof method** (iterated Bauer–Muir / cleared `MatrixGauge` continued fractions, bivariate Wilf–Zeilberger deformation, or polynomial Beta-differential residue elimination). No result is claimed as a new proof paradigm or as having unqualified priority over uninspected paywalled papers.

---

## 1. Executive Summary

| Metric | Stage 8 | Stage 9 | Stage 10 | Stage 11 | Stage 12 | Cumulative (Stages 8–12) |
|---|---:|---:|---:|---:|---:|---:|
| Unqualified `L2-Confirmed` | `3` | `0` | `0` | `0` | `+3` | **`6`** |
| Corpus-qualified `L2-Confirmed` | `2` | `0` | `0` | `+14` | `+16` | **`32`** |
| **Total `L2-Confirmed` families** | **`5`** | **`0`** | **`0`** | **`+14`** | **`+19`** | **`38`** |
| Collapsed method-families | `5` (`3`+`2`) | `0` | `0` | `+1` qual. | `+2` unqual. | **`8`** (`5` unqual. + `3` qual.) |
| `L1-Only` families (Track A / Track B `numeric`) | `7` Track A | `4` Track A + `4` Track B | `0` | `0` | `0` | `11` Track A + `4` Track B `numeric` |
| `Known` / `Known-Equivalent` (`0` credit) | `14` groups | `27+` groups | `80` (`67`+`13`) | `6` (`11A-P1..P6`) | `7` (`12A-1..4, 6..8`) | `134+` families/groups (`0` credit) |

Cumulative verification and audit footprint across Stages 8–12:
- **Trusted kernel**: 100% pure Rust (`crates/verify`, zero C dependencies, zero false proofs).
- **Negative mutation screening**: `100.0%` rejection across all Stage 8–12 discovery campaigns (`0` mutations accepted).
- **Full-text arXiv corpus**: `27` distinct arXiv e-prints audited in full LaTeX source (`22` unique Track B e-prints across `43` `.tex` files, `2,989,062` bytes in Stage 12 + `5` Track A inequality e-prints `1210.3875`, `1509.01578`, `2004.08882`, `2106.10877`, `2212.05968`).
- **Live OEIS JSON API queries**: `226+` live queries across Stages 8–12 (`35` Stage 8 + `8` Stage 9 + `9` Stage 10 + `61` Stage 11 + `113` Stage 12).
- **`PLAN.md` target (`>= 25` independent `L2-Confirmed` results)**: **`38` achieved (`+13` above target)**.

---

## 2. Unqualified `L2-Confirmed` Families (`6` Families)

All `6` families below are `EvidenceLevel::Proved` in `crates/verify/src/pcf/` and absent from all audited full-text arXiv e-prints (including Cohen `arXiv:2607.06581` and `arXiv:2409.06086`, David `arXiv:2303.09318` and `arXiv:2308.02567`, Elimelech et al. `arXiv:2308.11829`) and all live OEIS queries.

| # | Family ID | Stage (Disc. / Audit) | Mathematical Statement & Verifier Scope | Exact Caveats & Closest Literature |
|---:|---|---|---|---|
| **1** | `6C-1/4A` | Stages 2, 4, 6 / Stage 8 | Depth-1..4 iterated quadratic Bauer–Muir PCFs (`16` PCFs) for ${}_2F_1(1, 1; r + 1/2; -1/(4p))$ ($r \in \{1..4\}$): $a^{(k)}(n,p) = 2np(n-1)(n-k)(2n+2r-2k-3)$, $b^{(k)}(n,p) = (4p-1)n^2 + ((4r-2)p+2k)n$ with exact `prefix_scales` (`proved` Euler-series equivalence for all real $p \ge 2$). | Known method (iterated Bauer–Muir). **Speed caveat**: Cohen `arXiv:2607.06581` `CF 6.7.2` achieves the same exponential rate $E = -4p$ ($P = 2k + 1/2$) at lower polynomial degree, and Gauss `CF 6.7.4–6.7.6` is strictly faster ($E = -(1+\sqrt{1+4p})^2$). |
| **2** | `6C-2/4B-1` | Stages 4, 6 / Stage 8 | Depth-1..3 iterated quadratic Bauer–Muir PCFs for $q$-th root Lerch–`arctan` integrals $\int_0^1 \frac{dx}{1 + x^q/p}$ ($q \in \{2, 3, 4\}$ plus cubic companion $2x$, including shifted-domain Depth-3): $a^{(k)} = np(n-1)(qn - (k+1)q + 1)^2$ with exact `prefix_scales` (`proved` for $p \ge 2$ or $p \ge p_{\min}$). | Known method (iterated Bauer–Muir). Absent from Cohen `2607.06581` and `2409.06086`; OEIS `A130861` matches only generic quadratic $b$. |
| **3** | `6C-3/4B-4` *(low-impact)* | Stages 4, 6 / Stage 8 | Depth-1..3 iterated quadratic Bauer–Muir PCFs for $(1 + 1/p)^{-1/q}$ ($q \in \{2, 3\}$) with shifted Depth-3 `prefix_scales` (`proved` for $p \ge 2$ or $p \ge p_{\min}$). | **Low-impact / speed caveat**: strictly slower than Cohen `arXiv:2607.06581` `CF 6.5.5`, which achieves rate $(1+\sqrt{1+z})^4/z^2$ for $(1+z)^a$ at degree $(4, 2)$. |
| **4** | `12A-5` | Stage 12 / Stage 12 | Non-constant-Casoratian cleared `MatrixGauge` PCF ($\deg_n(\hat\phi) = 2$, $\deg(a) = 10$, $\deg(b) = 4$) for $s = 3$ alternating Hurwitz–Lerch $\sum_{k \ge 0} \frac{(-1)^k}{(qk+1)^3}$ ($q \in \{1..4\}$), boosting $\operatorname{lc}(b)^2/\operatorname{lc}(a): 9 \to 49$ (`proved`, `24/24` mutations rejected, `8/8` OEIS zero-hit). | **Speed/simplicity caveat**: Cohen `arXiv:2607.06581` `CF 6.14.1` (`cohenfunctions.tex:5719-5735`, $\operatorname{lc}(b)^2/\operatorname{lc}(a) = 9(2k+1)^2$) and `CF 5.5.1` ($q = 2$) reach `81` at $k = 1$ with lower degree `(8, 3)`. |
| **5** | `12A-9` | Stage 12 / Stage 12 | Even-multiplier $(2d+2)$ parabolic Bauer–Muir tower (`SeidelSternInverseSquare`) for ${}_3F_2(1, 1/2, p; 5/2, p+2; -1)$ with 4 distinct linear factors: $a_d = (2n-2d-1)(2n-2d+1)(n+p-d-1)(n+p-d)$, $b_d = (2d+2)(4n+2p-4d+1)$, $\phi_1 = 8p^2 - 8p - 70$, $\phi_2 = 24p^2 - 24p - 594$, boosting $\operatorname{lc}(b)^2/\operatorname{lc}(a): 16 \to 64 \to 144$ (`proved`, `6/6` mutations rejected, `2/2` OEIS zero-hit). | Distinct from Cohen `CF 6.10.42` (which has squared factors and odd multipliers $2k+1$). **Partial-fraction caveat**: the series limit decomposes linearly into $1, \beta(1/2), \beta(p)$. |
| **6** | `12A-10` | Stage 12 / Stage 12 | Even-multiplier $(2d+2)$ parabolic Bauer–Muir tower (`SeidelSternInverseSquare`) for ${}_3F_2(1, p, p+1; p+2, p+3; -1)$ with double-pole factor: $a_d = (n+p-d-1)(n+p-d)^2(n+p-d+1)$, $b_d = (2d+2)(2n+2p-2d+1)$, constant $\phi_1 = -16$, boosting $\operatorname{lc}(b)^2/\operatorname{lc}(a): 16 \to 64$ (`proved`, `6/6` mutations rejected, `2/2` primary OEIS zero-hit). | Distinct from Cohen `CF 6.12.1` (numerator $(n+z)^4$). Tail-only OEIS queries match generic `A047928` and `A017113`. **Partial-fraction caveat**: the limit decomposes linearly into $1/(p+1), \beta(p), \beta_1(p+1)$. |

---

## 3. Corpus-Qualified `L2-Confirmed` Families (`32` Families)

All `32` families below are verified in `crates/verify` and absent from all audited full-text arXiv e-prints and live OEIS queries, but remain **corpus-qualified** because three primary journal papers covering the underlying general methods could not be inspected in full text without bypassing paywalls or publisher gates:
1. **W. Chu & W. Zhang (2014)**, *Accelerating Dougall's ${}_5F_4$-sum and infinite series involving $\pi$*, *Math. Comp.* 83(285):475–512 (`10.1090/S0025-5718-2013-02701-9`, HTTP `403`). Affects `6A-2/6A-3`, `11B-1..5`, `12B-1..9`.
2. **C. Li & W. Chu (2025/2026)**, *Series of convergence ratios "$\pm 4/27$" containing harmonic numbers*, *Demonstr. Math.* 59(1), 20250278 (`10.1515/dema-2025-0278`, HTTP `202` HTML challenge). Affects `6A-2/6A-3`, `11B-1..5`, `12B-1..9`.
3. **Y. Wang, Y. Li & C. Xu (2022)**, *Evaluations of some Euler–Apéry-type series*, *IJPAM* 53(4):849–864 (`10.1007/s13226-021-00191-9`, Springer paywall/cookie redirect). Affects `FC-MS`, `11C-1..9`, `12C-1..7`.

### 3.1 Asymmetric Bivariate WZ Series Families (`15` Corpus-Qualified Families: `6A-2/6A-3`, `11B-1..5`, `12B-1..9`)

Verifier scope disclosure: `verify_two_index_deformed_sum` certifies infinite-sum equality modulo $(s^5, t^4)$ around $(s, t) = (0, 0)$ at the stated $(\delta, a_0)$, and `verify_shift_deformed_two_index_sum` certifies shift-deformed Taylor coefficients at positive orders $a \in \{1..4\}$ (not unrestricted generating-function equality at arbitrary finite rational shifts). Pending Chu–Zhang (2014) and Li–Chu (2025/2026).

| # | Family ID | Stage | Kernel $(c_1, c_2)$ / $(\delta, a_0)$ | Geometric Rate $\rho$ | Cert Terms (`2D` / `Shift`) | `EvidenceLevel` & Notes |
|---:|---|---|---|---|---|---|
| **7** | `6A-2/6A-3` | Stages 4, 6 / Stage 8 | `D3 (2, 1)` `A_alt` & `A_pos`, $(0, a_0)$ | $\pm 4/27$ | `36` / `63` (2D certs) | `proved` ($\mathbb{R}[s,t]/(s^5,t^4)$). Generates `16G`, `9L(2,\chi_{-3})`, $\beta(3,5,6)$, $\zeta(5,6)$. |
| **8** | `11B-1` | Stage 11 | `D4 (3, 1)`, $(0, 1)$ | $-27/256$ | `30` / `26` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). |
| **9** | `11B-2` | Stage 11 | `D4 (1, 3)`, $(0, 1)$ | $-27/256$ | `49` / `45` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Distinct trailing pole vs `11B-1`. |
| **10** | `11B-3` | Stage 11 | `D5 (4, 1)`, $(0, 1)$ | $-256/3125$ | `45` / `40` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). |
| **11** | `11B-4` | Stage 11 | `D5 (3, 2)`, $(0, 1)$ | $+108/3125$ | `56` / `51` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Positive rate. |
| **12** | `11B-5` | Stage 11 | `D6 (5, 1)`, $(0, 1)$ | $-3125/46656$ | `63` / `57` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). |
| **13** | `12B-1` | Stage 12 | `D5 (2, 3)`, $(0, 1)$ | $-108/3125$ | `68` / `63` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Unblocked by `MAX_POLY_TERMS = 160`. |
| **14** | `12B-2` | Stage 12 | `D6 (1, 5)`, $(0, 1)$ | $-3125/46656$ | `121` / `115` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Distinct from `11B-5` (`63/57` terms). |
| **15** | `12B-3` | Stage 12 | `D7 (6, 1)`, $(0, 1)$ | $-46656/823543$ | `84` / `77` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). |
| **16** | `12B-4` | Stage 12 | `D7 (5, 2)`, $(0, 1)$ | $+12500/823543$ | `99` / `92` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Positive rate. |
| **17** | `12B-5` | Stage 12 | `D7 (4, 3)`, $(0, 1)$ | $-6912/823543$ | `115` / `108` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). |
| **18** | `12B-6` | Stage 12 | Catalan `D3 (2, 1)`, $(1/2, 1/4)$ | $-4/27$ | `18` / `15` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Single-kernel $[t^1]=-32G, [t^3]=-512\beta(4)$. |
| **19** | `12B-7` | Stage 12 | Catalan `D5 (2, 3)`, $(1/2, 1/4)$ | $-108/3125$ | `68` / `63` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Single-kernel $[t^1]=-32G, [t^3]=-512\beta(4)$. |
| **20** | `12B-8` | Stage 12 | Dirichlet-$\chi_{-3}$ `D4 (3, 1)`, $(1/3, 1/3)$ | $-27/256$ | `30` / `26` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Single-kernel $[t^1]=-27 L(2, \chi_{-3})$. |
| **21** | `12B-9` | Stage 12 | Dirichlet-$\chi_{-3}$ `D5 (3, 2)`, $(1/3, 1/3)$ | $+108/3125$ | `56` / `51` | `proved` (dual, `12/12` mut., `4/4` OEIS zero-hit). Single-kernel $[t^1]=-27 L(2, \chi_{-3})$. |

### 3.2 Fuss–Catalan & Non-Unit Binomial Polynomial Beta-Differential Families (`17` Corpus-Qualified Families: `FC-MS`, `11C-1..9`, `12C-1..7`)

Verifier scope disclosure: L0 `PolyIdentity` certificates in `11C-1..9` and `12C-1..7` prove the exact polynomial differential recurrences $(t V_1(t))' = \sum_j w_j t^{Qj-1}(1-t)^{(P-Q)j-1}$ and $Q(1-t)(t V_s(t))' - Q C_s = (Q - Pt) V_{s-1}(t)$ with $C_s = \frac{P-Q}{Q} V_{s-1}(1)$. Linking these polynomial cores to infinite binomial series $\sum \binom{Pn+j}{Qn} z^n / n^p$ uses the classical Beta-integral / `ExactBinomialSeriesLiftCert` framework rather than a separate L0 infinite-series proof. Individual Beta-integral residues $C_2^{(d)}(P)$ remain `Known`. Pending Wang–Li–Xu (2022).

| # | Family ID | Stage | Binomial / Curve | Certified Orders / Symbolic Laws | `EvidenceLevel` & Extension-Credit Disclosures |
|---:|---|---|---|---|---|
| **22** | `FC-MS` | Stages 2, 4 / Stage 8 | $\binom{jn}{n}$, $Q = 1$ | Multi-shift cancellation for $p \in \{3, 4, 5\}$, universal $p=3, m=1$ law $w(j) = (1, -2(2j-1))$, exact $C_3^{(d)}(j)/C_2^{(d)}(j)$ & $C_4^{(1)}(j)$, and $p=4, m=1$ normalized polynomial-weight obstruction. | `proved` (`5` L0 polynomial cores) + `checked` (`114` laws & $j \in 2..=12$ evaluations). Excludes `FC-C2` (`Known`). |
| **23** | `11C-1` | Stage 11 | $\binom{3n}{n}$, $t(1-t)^2$ | $p = 6$ (1-log + pure-rat $C_6 = 0$), $p = 7$ (1-log). | `proved` (`19` L0 steps, `18/18` mut.). **Extension credit**: extends `FC-MS` ($p \le 5$) to $p \in \{6, 7\}$. |
| **24** | `11C-2` | Stage 11 | $\binom{4n}{n}$, $t(1-t)^3$ | $p = 6, 7$ (1-log). | `proved` (`13` L0 steps, `12/12` mut.). **Extension credit**: extends `FC-MS` ($p \le 5$) to $p \in \{6, 7\}$. |
| **25** | `11C-3` | Stage 11 | $\binom{5n}{n}$, $t(1-t)^4$ | $p = 6$ (1-log). | `proved` (`6` L0 steps, `6/6` mut.). **Extension credit**: extends `FC-MS` ($p \le 5$) to $p = 6$. |
| **26** | `11C-4` | Stage 11 | $\binom{5n}{2n}$, $t^2(1-t)^3$ | $p = 3$ (1-log + pure-rat), $p = 4, 5$. | `proved` (`15` L0 steps, `24/24` mut.). First non-unit $Q = 2$ curve outside Xu `2512.18121`. |
| **27** | `11C-5` | Stage 11 | $\binom{7n}{2n}$, $t^2(1-t)^5$ | $p = 3, 4$. | `proved` (`7` L0 steps, `12/12` mut.). Non-unit $Q = 2$. |
| **28** | `11C-6` | Stage 11 | $\binom{7n}{3n}$, $t^3(1-t)^4$ | $p = 3, 4$. | `proved` (`7` L0 steps, `12/12` mut.). Non-unit $Q = 3$. |
| **29** | `11C-7` | Stage 11 | $\binom{8n}{3n}$, $t^3(1-t)^5$ | $p = 3, 4$. | `proved` (`7` L0 steps, `12/12` mut.). Non-unit $Q = 3$. |
| **30** | `11C-8` | Stage 11 | $\binom{9n}{4n}$, $t^4(1-t)^5$ | $p = 3$. | `proved` (`3` L0 steps, `6/6` mut.). Non-unit $Q = 4$. |
| **31** | `11C-9` | Stage 11 | Symbolic $\binom{Pn}{2n}$, $Q = 2$ | $w_2(P) = (3, -2(2P-1)(2P-3))$ + $p = 4$ deg-$\le 5$ Lagrange obstruction at $P = 17$. | `proved` (`3` L0 steps in $\mathbb{Q}[P,t,u]$ & $\mathbb{Q}[P]$, `6/6` mut.). Obstruction excludes normalized polynomial weights of degree $\le 5$ only; individual $C_2^{(d)}(P)$ remain `Known`. |
| **32** | `12C-1` | Stage 12 | Symbolic $\binom{Pn}{3n}$, $Q = 3$ | $w_3(P) = (15, -2(2P-5)(2P-3)(2P-1))$ + $p = 4$ deg-$\le 5$ obstruction. | `proved` (`3` L0, `6/6` mut.). Obstruction excludes deg-$\le 5$ normalized polynomial weights only; individual $C_2^{(d)}(P)$ remain `Known`. |
| **33** | `12C-2` | Stage 12 | Symbolic $\binom{Pn}{4n}$, $Q = 4$ | $w_4(P) = (105, -2(2P-7)(2P-5)(2P-3)(2P-1))$ + $p = 4$ deg-$\le 5$ obstruction. | `proved` (`3` L0, `6/6` mut.). Obstruction excludes deg-$\le 5$ normalized polynomial weights only; individual $C_2^{(d)}(P)$ remain `Known`. |
| **34** | `12C-3` | Stage 12 | $\binom{8n}{5n}$, $t^5(1-t)^3$ | $p = 4$ (std + pure-rat $C_4 = 0$), $p = 5, 6$ ($\deg V_6 = 38$). | `proved` (`19` L0, `24/24` mut.). **Symmetry & extension-credit disclosure**: $\binom{8n}{5n} = \binom{8n}{3n}$ (`11C-7`, $t \leftrightarrow 1-t$; $p=4$ std shares numerator `66724044695267442619`). Counted per Stage 11 extension rule for advancing to $p=4$ pure-rat, $p=5$, and $p=6$. |
| **35** | `12C-4` | Stage 12 | $\binom{9n}{2n}$, $t^2(1-t)^7$ | $p = 4$ (std + pure-rat), $p = 5$. | `proved` (`13` L0, `18/18` mut.). |
| **36** | `12C-5` | Stage 12 | $\binom{10n}{3n}$, $t^3(1-t)^7$ | $p = 4, 5$. | `proved` (`9` L0, `12/12` mut.). |
| **37** | `12C-6` | Stage 12 | $\binom{11n}{2n}$, $t^2(1-t)^9$ | $p = 4$ (std + pure-rat), $p = 5$. | `proved` (`13` L0, `18/18` mut.). |
| **38** | `12C-7` | Stage 12 | $\binom{11n}{3n}$, $t^3(1-t)^8$ | $p = 4, 5$. | `proved` (`9` L0, `12/12` mut.). |

---

## 4. Conservative Collapsed Method-Family View (`8` Families)

Grouping all instances that share one algebraic construction ansatz gives **`8` conservative overarching method-families** (`5` unqualified + `3` corpus-qualified):

1. **Unqualified #1 (`6C-1/4A`)**: Iterated quadratic Bauer–Muir PCFs for ${}_2F_1(1, 1; r+1/2; -1/(4p))$.
2. **Unqualified #2 (`6C-2/4B-1`)**: Iterated quadratic Bauer–Muir PCFs for $q$-th root Lerch–`arctan` integrals.
3. **Unqualified #3 (`6C-3/4B-4`)**: Iterated quadratic Bauer–Muir PCFs for $(1 + 1/p)^{-1/q}$ (low-impact).
4. **Unqualified #4 (`12A-5`)**: Non-constant-Casoratian degree-`(10, 4)` cleared `MatrixGauge` for $s = 3$ alternating Hurwitz–Lerch series (`lc(b)^2/lc(a): 9 -> 49`).
5. **Unqualified #5 (`12A-9 / 12A-10`)**: Even-multiplier $(2d+2)$ parabolic Bauer–Muir ${}_3F_2(-1)$ towers (`lc(b)^2/lc(a): 16 -> 64 -> 144`). *(Gives `9` collapsed families if `12A-9` — 4 distinct linear factors with quadratic $\phi_1(p)$ — and `12A-10` — double-pole factor with constant $\phi_1 = -16$ — are counted separately.)*
6. **Corpus-Qualified #1 (`6A-2/6A-3` + `11B-1..5` + `12B-1..9`)**: Asymmetric Pochhammer bivariate WZ deformation ansatz (`15` certified families across $D \in \{3..7\}$ and $\delta \in \{0, 1/2, 1/3\}$). *(Gives `10` collapsed families if shifted-$\delta$ single-kernel Catalan/Dirichlet-$\chi_{-3}$ families `12B-6..9` and `12A-9`/`12A-10` are both split.)*
7. **Corpus-Qualified #2 (`FC-MS` + `11C-1..3`)**: Unit-ratio $Q = 1$ Fuss–Catalan polynomial Beta-differential core (`p \in \{3..7\}`).
8. **Corpus-Qualified #3 (`11C-4..9` + `12C-1..7`)**: Non-unit symmetry-normalized $Q \in \{2, 3, 4\}$ generalized binomial polynomial Beta-differential core and degree-$\le 5$ symbolic-$P$ obstructions (`12C-3` uses $Q = 5$, which reduces to $Q = 3$ via $\binom{8n}{5n} = \binom{8n}{3n}$).

---

## 5. `L1-Only` Discoveries (`0` L2 Credit)

### 5.1 Track A Sharp Parametric Inequality Theorems (`proved` Pure-L0, Capped at `L1-Only`)

All Track A theorems below are independently verified in pure L0 (`crates/verify/src/sharp_param.rs`) with exact `BigRational` boundary counterexamples (`disproved`) and zero matches in the `5` audited Track A arXiv e-prints (`1210.3875`, `1509.01578`, `2004.08882`, `2106.10877`, `2212.05968`). They remain strictly **`L1-Only`** because primary inequality journals and monographs (*GM-B*, *JIPAM*, *MIA*, *JMI*, *Crux Mathematicorum*, *JMAA*, *JPAA*, Mitrinović–Vasić, Kuang, Bullen) could not be inspected in full text.

| Theorem ID(s) | Stage | Mathematical Content | `EvidenceLevel` | Audit Status |
|---|---|---|---|---|
| `A1`–`A3` | Stage 3 | Joint compensating negative-power product-simplex bounds ($a < n - 1 < b$, sharp threshold $\lambda^*(a, b; n)$). | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 8 audit) |
| `5B1` | Stage 5 | Curved quadratic phase boundary $a^2 + 3ab + 4b^2 = a + 4b$ with asymmetric interior double-root minimum $(18 - 8\sqrt{2})/7$. | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 8 audit) |
| `5C2` | Stage 5 | Contraharmonic mean ratio vs $(Q, A, G)$ with irrational transition $p^* = 1 + \sqrt{2}/2$ ($p = 2$ is `Known`). | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 8 audit) |
| `7C1` | Stage 7 | 3-var shifted quartic $K = 4$ multi-phase theorem with radical edge stationary point and $C^1$-smooth bifurcations ($19 - 22b - 5b^2 < 54 - 18b^2 < 36b + 72$). | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 8 audit) |
| `7C2` | Stage 7 | 4-var four-stratum simplex envelope $p_3 - a p_2 + b xyzw$ ($112 - 9b < 160 < 288$). | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 8 audit) |
| `9T1`–`9T4` | Stage 9 | Four $K = 3$ radical sharp parametric theorems (`3,805` L0 steps, `14/14` boundary counterexamples, `24/24` mutations rejected; `9T2`/`9T4` pass Gate 3 on actual gaps, `9T1`/`9T3` surrogate diagnostic only). | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 9 audit) |
| Remaining `B1–B2`, `C1–C2`, `5A`, `5B2`, `5C1`, `7A`, `7B` | Stages 3, 5, 7 | Parametric Padé-radical, Maxwell bitangent, and $K \in \{3, 4\}$ cyclic/symmetric envelopes (excluding `Known` specializations `5A3(a=1/2)`, `5B2((1,1),(2,0))`, `5C3`). | `proved` (L0) / `disproved` boundaries | `L1-Only` (Stage 8 audit) |

### 5.2 Track B `numeric`-Only Stage 9 Leads (`L1-Only`, Unproved)

Four Stage 9 PSLQ groups showed zero hits in audited arXiv texts (`14` e-prints) but remain **`L1-Only`** because they carry `EvidenceLevel::Numeric` only (no proof certificate yet) and paywalled tables were not audited: `9C-077` (`(0, 1, 1)` $\sum (138n^2-102n+21)/(n^2(2n-1)^2\binom{3n}{n}) = 2\pi^2$), `9D-008` / `9D-020` (harmonic inverse-binomial), `9D-A` `(-1/2)^n` harmonic group, and `9D-019` (`8^n/(\binom{2n}{n}^2 \binom{3n}{n}) = (2/27)^n` Pochhammer kernel).

---

## 6. Summary of `Known` and `Known-Equivalent` Downgrades (`0` Novelty Credit)

Strict full-text arXiv, OEIS, and symbolic-equivalence screening downgraded every classical match, equivalence scaling, contraction, and one-line reduction to `0` novelty credit:

| Stage | Downgraded Families / Groups | `L-Level` | Primary Literature / Algebraic Reduction Basis |
|---|---|---|---|
| **Stage 8** | `FC-C2`, `6B` (`108` certs), `6A-1`, `6A-4`, `4B (r=1)`, `4B-3`, `4C`, `5A3 (a=1/2)`, `5B2 ((1,1),(2,0))`, `5C2 (p=2)`, `5C3`, `Row 138` (`[s^1]`, tail, `[s^2..s^4]`), `8.2b Fam. 3–4` | `Known` | Classical Beta/GKP Ch. 5 & Xu `2512.18121` eq. (3.11) (`6B`); Pilehrood `1104.3659` Thm. 1 (`6A-1`/`6A-4`); Cohen `2607.06581` `CF 6.4.1/6.17/6.18` (`4B`/`4C`); Chen–Liu–Lu `2610.16844` Thm. 1.2/2.6 & §2.3 (`Row 138`); 1-line Gosper telescopes (`8.2b Fam. 3–4`). |
| **Stage 9** | All `9` `9A` reps, all `10` `9B` reps, `6/7` `9C` kernels (`78/81` hits), `9D-016`, `9D-006` kernel (`9` hits) | `Known` | Pfaff / Chu–Vandermonde / Dixon / Delannoy / Apéry (`9A`/`9B`); Au `2312.14051` Ex. XII (`9C-002`); Hou–Sun `2604.15172` L153 (`9C-015`); Pilehrood `1104.3659` L605, L623, L1449 (`9C-045`, `9D-006`); Li–Chu + classical $\zeta(4)$ (`9D-016`); rational Beta integral (`9C-016`). |
| **Stage 10** | All `80` families: `31` Lane 10A CMF rays, `9` Lane 10B coboundaries, `40` Lane 10C irrationality families (`27` `Proved`, `13` `Checked`) | `67` `Known-Equivalent` + `13` `Known` | Telescoping Euler CFs of Gauss ${}_2F_1$/Beta/$\zeta(2)$ and reducible $SL_3(\mathbb{Z})$ determinant lifts (`10A`); classical 2- and 3-contractions (`10B`, Cohen `cohenbasic.tex:92–97`); equivalence scalings of periodic/Lambert/Bessel CFs and Gauss $\ln/\arctan$ CFs (`10C`, Cohen `cohenfunctions.tex:760,1313,1877,9045`). |
| **Stage 11** | `11A-P1..P6` (`6` cleared `MatrixGauge` PCFs) | `Known-Equivalent` | Exact Asymptotic Rate Invariance Theorem: `L_new(p) == L_old(p)` identically in $\mathbb{Q}(p)$ (`rho_new == rho_old`; `+0.31..+0.33` finite-$N$ digit shift only). |
| **Stage 12** | `12A-1..4` (`4` families) & `12A-6..8` (`3` families) | `Known` | Exact symbolic identity (`diff_a == 0, diff_b == 0` via `sympy`) with Cohen `arXiv:2607.06581` `CF 6.12.1` / `CF 5.4.25` / `cohenapery.tex:702–717` (`12A-1..4`) and `CF 6.10.42` (`12A-6..8`). Uncounted obstruction: `Dougall (4, 1, 1, 1)` (soundly rejected by `TailMajorant::Geometric`, `0` credit). |

---

## 7. Open Actions Before Any Public Priority Claim

1. Inspect full PDFs through institutional library access (never bypassing access controls) of **Chu & Zhang (2014)**, **Li & Chu (2025/2026)**, and **Wang, Li & Xu (2022)** before removing corpus qualification on `6A-2/6A-3`, `11B-1..5`, `12B-1..9`, `FC-MS`, `11C-1..9`, or `12C-1..7`.
2. Inspect print/paywalled primary inequality journals and monographs before upgrading any Track A theorem (`A1–A3`, `5B1`, `5C2`, `7C1`, `7C2`, `9T1–9T4`) above `L1-Only`.
3. Add Cohen `CF 6.12.1` and `CF 6.10.42` symbolic-equivalence checks to `ClassicalReductionRejector` in `crates/discover` so future PCF discovery campaigns reject those reductions automatically.
