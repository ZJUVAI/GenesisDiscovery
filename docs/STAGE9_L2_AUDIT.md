# Stage 9 L2 Full-Text arXiv and OEIS Literature Audit

Audit date: `2027-01-01` (UTC).
Scope: Independent L2 literature audit of Stage 9 Track B (`9A`, `9B`, all `7` grouped `9C` kernels, and `31` `Family 9D` hits) and Track A (`9T1`–`9T4`) results from:
- [TRACK_B_STAGE9_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_B_STAGE9_DISCOVERIES.md)
- [TRACK_A_STAGE9_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_A_STAGE9_DISCOVERIES.md)

Cumulative baseline: [STAGE8_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE8_L2_AUDIT.md) (`5` arXiv/OEIS-screened Track B families: `3` unqualified — `6C-1/4A`, `6C-2/4B-1`, `6C-3/4B-4` — plus `2` corpus-qualified — `FC-MS`, which awaits full-text inspection of Wang–Li–Xu (2022) *IJPAM* 53(4):849–864, and `6A-2/6A-3`, which awaits full-text inspection of Li & Chu *Demonstr. Math.*).

This report separates `EvidenceLevel` (`proved`, `numeric`, `disproved`) from `L-Level` (`L2-Confirmed`, `L1-Only`, `Known`). Every arXiv identifier in Section 3 was downloaded and extracted from `https://arxiv.org/e-print/<id>` on `2027-01-01` (and temporary directories in `/tmp` were deleted after inspection). Every OEIS hit in Section 4 was queried live from `https://oeis.org/search?fmt=json&q=...` on `2027-01-01`.

---

## 1. Definitions of L-Levels

- **L2-Confirmed**: Audited against full-text LaTeX sources of the closest arXiv papers and live OEIS queries. No exact match or trivial one-line specialization exists in the audited texts.
- **L1-Only**: Audited against web metadata, abstracts, and reachable arXiv texts, but one or more key primary sources (print monographs or paywalled journals) could not be inspected in full text (or the identity is `numeric` only and still awaits a proof certificate).
- **Known**: An exact match, a direct specialization, an elementary integral reduction, or a one-line Gosper/Pfaff/Chu–Vandermonde/Dixon reduction exists in the audited literature. Zero novelty credit is assigned.

---

## 2. Executive Count of Stage 9 and Cumulative L2-Confirmed Families

- **New Stage 9 `L2-Confirmed` families: `0`.**
- **Cumulative arXiv/OEIS-screened (`L2-Confirmed`) families across Stages 8–9: `5`** (unchanged from the Stage 8 baseline: `3` unqualified — `6C-1/4A`, `6C-2/4B-1`, `6C-3/4B-4` — plus `2` corpus-qualified — `FC-MS` awaiting Wang–Li–Xu (2022) *IJPAM* full text and `6A-2/6A-3` awaiting Li–Chu *Demonstr. Math.* full text).
- **Stage 9 `L1-Only` families: `8`**
  - Track A (`proved` / `disproved` boundaries, print/paywalled journals unreachable): `9T1`, `9T2`, `9T3`, `9T4` (`4`).
  - Track B (`numeric` PSLQ only, zero matches in audited arXiv e-prints, primary paywalled/print sources unreachable): `9C-077` (`(0,1,1)`), `9D-008` / `9D-020` (`H_n^{(2)}, H_n` inverse-binomial), `9D-A` `(-1/2)^n` harmonic group (`9D-001..003, 007, 010, 017, 018, 021`), and `9D-019` (`8^n / (C(2n,n)^2 C(3n,n))` = `(2/27)^n` Pochhammer kernel) (`4`).
- **Stage 9 `Known` families (downgraded, `0` novelty credit):**
  - All `9` representative Campaign `9A` identities (`9A-001`, `9A-006`, `9A-008`, `9A-016`, `9A-019`, `9A-057`, `9A-247`, `9A-249`, `9A-290`).
  - All `10` published Campaign `9B` identities (`9B-001`–`9B-006`, `9B-008`–`9B-010`, `9B-013`).
  - `6` of the `7` grouped Campaign `9C` kernels (`78` of `81` hits): `(0, 1, 1/2)`, `(1, 0, -1)`, `(1, 0, -1/2)`, `(1, 0, 1)`, `(3, 0, -8)`, `(3, 0, 16)`.
  - `9D-016` (`sum 1215 H_n^{(2)}/(n^2 C(2n,n)) = 7*pi^4`).
  - `9D-006` kernel (`9` hits on `(-27)^n / (C(2n,n)^2 C(3n,n))`).

---

## 3. Verified Full-Text arXiv Corpus (`14` unique e-prints, `http=200`)

| arXiv ID | Extracted `.tex` File | Size (bytes) | Track | Key Audit Finding |
|---|---|---:|---|---|
| `2312.14051` | `article.tex` | 100,251 | B | **Kam Cheong Au**, *Wilf-Zeilberger seeds and non-trivial hypergeometric identities*. Line 679 (Ex. XII) matches `9C-002` term-by-term. |
| `2602.08721` | `FCNT_proofread.tex` | 100,496 | B | **Kam Cheong Au**, *Discovering hypergeometric series with harmonic numbers via Wilf-Zeilberger seeds*. Contains `(-1)^(n-1)(10n-3)/(n^2(2n-1)C(2n,n))` harmonic variants (`L456–L492`); no exact match to `9D-008`, `9D-016`, `9D-019`, or `9D-020`. |
| `2604.15172` | `Eval.tex` | 41,852 | B | **Hou & Sun**. Line 153 matches `9C-015` exactly under `n -> n - 1` and multiplication by `-4`. |
| `2307.03086` | `p85iII.tex` | 69,197 | B | **Zhi-Wei Sun**. Related `C(2k,k)C(3k,k)` and `C(4k,k)` series; no exact match to `9C-077` or `9D-019`. |
| `2512.18121` | `AperyCotour01202026.tex` | 60,075 | B | **Ce Xu**, *Contour Integration and Cyclotomic Apéry-Like Series*. Related contour method; no exact match to `9C`/`9D` representatives. |
| `hep-th/0004153` | `main.tex` | 37,335 | B | **Borwein–Broadhurst–Kamnitzer**, *Central Binomial Sums, Multiple Clausen Values and Zeta Values*. Inverse central binomial framework. |
| `hep-th/0303162` | `dk2_b.tex` | 198,707 | B | **Davydychev–Kalmykov**. Inverse central binomial / polylogarithm framework. |
| `1104.3659` | `main.tex` | 74,315 | B | **Pilehrood & Pilehrood**. Line 605 matches `zeta(2)` part of `9C-045`. Lines 623 & 1449 match **`9D-006` term-by-term** (`K = sum (15n-4)(-27)^(n-1)/(n^3 C(2n,n)^2 C(3n,n))`, `K = L(2, chi_-3)`). |
| `math/0505270` | `main.tex` | 38,154 | B | **Bailey–Borwein–Bradley**, *Experimental Determination of Apéry-Like Identities*. Related `C(3n,n)` context. |
| `1210.3875` | `main.tex` | 21,058 | A | **Gen-Di Wang**, sharp mean inequalities. No match to `9T1`–`9T4`. |
| `1509.01578` | `main.tex` | 27,072 | A | **Sergey Sadov**. No match to `9T1`–`9T4`. |
| `2004.08882` | `main.tex` | 26,512 | A | **Andrzej Czarnecki**. No match to `9T1`–`9T4`. |
| `2106.10877` | `main.tex` | 111,771 | A | **Sergey Sadov**, Shapiro lower bounds. No match to `9T1`–`9T4`. |
| `2212.05968` | `main.tex` | 52,501 | A | **Sergey Sadov**, cyclic sums to graph sums. No match to `9T1`–`9T4`. |

---

## 4. Live OEIS Queries Executed (`2027-01-01`)

| Stage 9 ID | Query | OEIS Hit | Classical Identification |
|---|---|---|---|
| `9A-006` | `1,-5,33,-245,1921` / abs | `A084771` | Coefficients of `1/sqrt(1 - 10*x + 9*x^2)` |
| `9A-008` | `1,-3,13,-63,321` / abs | `A001850` | Central Delannoy numbers `Sum C(n,k) C(n+k,k)` |
| `9A-016` | `1,3,19,147,1251` | `A005258` | Apéry numbers `Sum C(n,k)^2 C(n+k,k)` |
| `9A-057` | `1,13,321,8989,265729` | `0` direct hits | Verified algebraically to equal `A001850(2n)` (`9A-008` at `n -> 2n`) |
| `9A-247` | `1,-6,90,-1680,34650` / abs | `A006480` | De Bruijn's `S(3,n) = (3n)!/(n!)^3` (Dixon's theorem) |
| `9A-290` | `1,2,6,20,70` | `A000984` | Central binomial coefficients `C(2n,n)` (Chu–Vandermonde) |
| `9A-019` den | `1,3,15,35,315` | `A001803` | Denominators in `(1 - x)^(-3/2)` (`9A-019` num `1,2,7,12,83`: `0` hits) |
| `9A-249` den | `1,3,15,35,315` | `A001803` | Denominators in `(1 - x)^(-3/2)` (Beta integral / Chu–Vandermonde) |

---

## 5. Master Audit Table for Stage 9 Families

### 5.1 Campaigns `9A`, `9B`, and All `7` Grouped `9C` Kernels (`81` Hits)

| Family / Kernel | Campaign | `EvidenceLevel` | `L-Level` | Audit Finding / Exact Reduction |
|---|---|---|---|---|
| `9A-001`, `9A-019` | 9A | `proved` | `Known` | Exact Pfaff transformations `{}_2F_1(-n, b; c; z) = (1-z)^n {}_2F_1(-n, c-b; c; z/(z-1))` at `(1/2, 2, 2)` and `(1/2, 3/2, -1)`. |
| `9A-006`, `9A-008`, `9A-016`, `9A-057` | 9A | `proved` | `Known` | `A084771`, Central Delannoy `A001850`, Apéry `A005258`, and `A001850(2n)`. |
| `9A-247`, `9A-249`, `9A-290` | 9A | `proved` | `Known` | Dixon `A006480`, Beta/Chu–Vandermonde `A001803`, and Chu–Vandermonde `A000984`. |
| `9B-001` | 9B | `proved` (eq) / `numeric` (val) | `Known` | `9A-249` `TransformedSeriesCert` (`proved`) + standalone Row-138 `ShiftDeformedTwoIndexSumCert` (verified separately; summand-binding composition not yet verified end-to-end, so `(7/4)*zeta(3)` evaluation is `numeric`). Stage 8 downgraded Row 138 `[s^1]` & tail to `Known`. |
| `9B-002` | 9B | `proved` (eq) / `numeric` (val) | `Known` | `9A-290` `TransformedSeriesCert` (`proved`) + standalone Koecher–Apéry `TwoIndexDeformedSumCert` (verified separately; summand-binding composition not yet verified end-to-end, so `(2/5)*zeta(3)` evaluation is `numeric`). Classical Apéry series. |
| `9B-003` | 9B | `proved` (eq) / `numeric` (val) | `Known` | `9A-019` weighted by `(1/2)^n/(n+1)`; reduces to elementary integral `int_0^1 (4/(1+t^2)) ln(4/(3-t^2)) dt = (4/3)*G` (verified to `0.00e+00`). |
| `9B-004..006, 008..010, 013` | 9B | `proved` (eq) / `numeric` (val) | `Known` | Order-1 `Sum == ClosedTerm` classical reductions. |
| `(0, 1, 1)` `9C-077` (`3` hits) | 9C | `numeric` | `L1-Only` | `sum (138n^2-102n+21)/(n^2(2n-1)^2 C(3n,n)) = 2*pi^2`. No exact match in `14` audited arXiv e-prints or web search; `numeric` only and `C(3n,n)` print literature (Chu–Zhang, Campbell) not fully audited. |
| `(0, 1, 1/2)` `9C-016` (`36` hits) | 9C | `numeric` | `Known` | Elementary Beta integral `1/(n*C(3n,n)) = int_0^1 x^(n-1)(1-x)^(2n) dx` with `Q`-factorable denominator `2 - x(1-x)^2 = (2 - x)(x^2 + 1)` yielding `pi/10 - ln(2)/5`. |
| `(1, 0, -1)` `9C-045` (`3` hits) | 9C | `numeric` | `Known` | **Exact term-by-term identity**: `6*zeta(2)` (Pilehrood & Pilehrood `1104.3659` L605) `+ 2*zeta(3)` (Apéry's series). Verified: `(-30n^2-n+5)/(n^3(2n-1)) = -3(10n-3)/(n^2(2n-1)) - 5/n^3`. |
| `(1, 0, -1/2)` `9C-001, 019, 030` (`21` hits) | 9C | `numeric` | `Known` | Classical `arsinh` / `Li_3(1/2)` inverse central binomial evaluation at `2*arsinh(1/(2*sqrt(2))) = ln(2)` (cf. `hep-th/0004153`, `hep-th/0303162`). |
| `(1, 0, 1)` `9C-042` (`9` hits) | 9C | `numeric` | `Known` | Classical `18 * sum 1/(n^2 C(2n,n)) = pi^2` plus a rational Gosper telescope summing to `3`. |
| `(3, 0, -8)` `9C-002, 022, 029` (`3` hits) | 9C | `numeric` | `Known` | `9C-002` is an **exact term-by-term identity** with Kam Cheong Au `2312.14051` Ex. XII (`L679`: `-2*G`). `9C-022` and `9C-029` differ by exact 1-line Gosper telescopes (`-F(1) = -1, +1`). |
| `(3, 0, 16)` `9C-015, 008, 017` (`6` hits) | 9C | `numeric` | `Known` | `9C-015` is an **exact `n -> n - 1` shift (times `-4`)** of Hou & Sun `2604.15172` L153 (`pi^2/4`, diff `0.0`). `9C-017` and `9C-008` differ by exact 1-line Gosper telescopes (`-F(1) = +2, -6`). |

### 5.2 Campaign `9D` (`31` Initially Audited Hits; `36` After H2 Shift-Ratio Fix: `11` `9D-A` + `25` `9D-B`)

*(Note: After fixing the H2 shift ratios for `C4OverC2Cubed` and `InvC4C2`, Campaign `9D` expanded from `31` to `36` `numeric` hits, adding `5` hits on `1/(C(4n,2n) C(2n,n))` at `z = +-16` targeting `G` and `pi^2` that are not yet L2-audited and therefore carry zero novelty credit.)*

| Family / ID | Subfamily | `EvidenceLevel` | `L-Level` | Audit Finding / Exact Reduction |
|---|---|---|---|---|
| `9D-016` (`1215 H_n^{(2)}/(n^2 C(2n,n)) = 7*pi^4`) | `9D-A` | `numeric` | `Known` | **Exact sum** of Chunli Li & Wenchang Chu (*AIMS Math.*) `sum H_{n-1}^{(2)}/(n^2 C(2n,n)) = pi^4/1944` plus classical `sum 1/(n^4 C(2n,n)) = 17*pi^4/3240` (`1/1944 + 17/3240 = 7/1215`). |
| `9D-008` (`(-1)^n(25n^2+10n)H_n^{(2)}/(n^2(2n+1)C(2n,n)) = -4*zeta(3)`) | `9D-A` | `numeric` | `L1-Only` | Simplifies to `sum (-1)^n H_n^{(2)}/C(2n,n) * (10/n + 5/(2n+1)) = -4*zeta(3)`. No exact match in `14` audited arXiv e-prints (incl. `2602.08721`) or web search; `numeric` only and paywalled Li–Chu / Xu–Wang tables not fully audited. |
| `9D-020` (`(27n^2+18n)H_n/(n^2(2n+1)C(2n,n)) = pi^2`) | `9D-A` | `numeric` | `L1-Only` | No exact match in audited arXiv e-prints or web search; `numeric` only and paywalled harmonic-binomial literature not fully audited. |
| `9D-001..003, 007, 010, 017, 018, 021` (`(-1/2)^n H_kind / C(2n,n)`) | `9D-A` | `numeric` | `L1-Only` | Shares `2*arsinh(1/(2*sqrt(2))) = ln(2)` kernel. No exact match in audited arXiv e-prints; `numeric` only and paywalled harmonic `arsinh` tables not fully audited. |
| `(-27)^n / (C(2n,n)^2 C(3n,n))` (`9` hits: `9D-004..006, 009, 011..015`) | `9D-B` | `numeric` | `Known` | `9D-006` (`27*L(2, chi_-3)`) is an **exact term-by-term match** to Pilehrood & Pilehrood `1104.3659` L623 & L1449 (`K = sum (15n-4)(-27)^(n-1)/(n^3 C(2n,n)^2 C(3n,n))`, `K = L(2, chi_-3)`). Other `8` hits are Gosper-related shifts on the same kernel. |
| `8^n / (C(2n,n)^2 C(3n,n))` (`11` hits: `9D-019, 022..031`) | `9D-B` | `numeric` | `L1-Only` | Pochhammer form: `sum (2/27)^n (1)_n^3/((1/2)_n(1/3)_n(2/3)_n) * (20n-6)/n^3 = pi^2`. No exact match in `14` audited arXiv e-prints or web search. Kept at `L1-Only` because it is `numeric` only and paywalled Chu–Zhang (2014) *Math. Comp.* is not inspected in full text. Strongest Stage 9 Track B candidate for WZ proof. |

### 5.3 Track A Stage 9 (`9T1`–`9T4`)

| ID | `EvidenceLevel` | `L-Level` | Audit Finding |
|---|---|---|---|
| `9T1`–`9T4` | `proved` / `disproved` (boundary) | `L1-Only` | No match in reachable arXiv texts (`1210.3875`, `1509.01578`, `2004.08882`, `2106.10877`, `2212.05968`) or web search. Primary inequality journals (*GM-B*, *JIPAM*, *MIA*, *JMI*, *Crux*, *JMAA*, *JPAA*) unreachable. |

---

## 6. Key Downgrades Summary (`Known`, `0` Novelty Credit)

1. **`9D-006` kernel (`9` hits, `(-27)^n / (C(2n,n)^2 C(3n,n))`) → `Known`**: Exact term-by-term match to Pilehrood & Pilehrood `1104.3659` L623 & L1449.
2. **`9D-016` (`1215 H_n^{(2)} / (n^2 C(2n,n)) = 7*pi^4`) → `Known`**: Exact sum of Li–Chu `sum H_{n-1}^{(2)}/(n^2 C(2n,n)) = pi^4/1944` and classical `sum 1/(n^4 C(2n,n)) = 17*pi^4/3240`.
3. **`9C-045` (`pi^2 + 2*zeta(3)`) → `Known`**: Exact term-by-term sum of `6*zeta(2)` (`1104.3659` L605) and `2*zeta(3)` (Apéry).
4. **`9C-042` (`3 + pi^2`) → `Known`**: Classical `18 * sum 1/(n^2 C(2n,n)) = pi^2` plus rational Gosper telescope summing to `3`.
5. **`9C-002` / `9C-022` / `9C-029` → `Known`**: Exact match to Kam Cheong Au `2312.14051` Ex. XII (`L679`) plus 1-line Gosper telescopes.
6. **`9C-015` / `9C-008` / `9C-017` → `Known`**: Exact `n -> n - 1` shift (times `-4`) of Hou & Sun `2604.15172` L153 plus 1-line Gosper telescopes.
7. **`9C-001` / `9C-019` / `9C-030` → `Known`**: Classical `arsinh` / `Li_3(1/2)` evaluation at `2*arsinh(1/(2*sqrt(2))) = ln(2)`.
8. **`9C-016` kernel (`36` hits, `(1/2)^n / C(3n,n)`) → `Known`**: Elementary Beta integral with `Q`-factorable denominator `2 - x(1-x)^2 = (2 - x)(x^2 + 1)`.
9. **`9B-001..006, 008..010, 013` and all `9` `9A` reps → `Known`**: Row-138, Apéry, elementary Pfaff arctan-log integral (`9B-003`), Pfaff, Chu–Vandermonde, Dixon, Delannoy, and `A084771`.
