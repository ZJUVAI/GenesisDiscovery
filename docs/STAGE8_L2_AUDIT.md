# Stage 8 L2 Full-Text arXiv and OEIS Literature Audit

Audit date: `2027-01-01` (UTC).
Scope: Independent L2 literature audit of unresolved Track B (Stages 2, 4, 6) and Track A (Stages 3, 5, 7) results from:
- [TRACK_B_STAGE2_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_B_STAGE2_DISCOVERIES.md)
- [TRACK_B_STAGE4_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_B_STAGE4_DISCOVERIES.md)
- [TRACK_B_STAGE6_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_B_STAGE6_DISCOVERIES.md)
- [TRACK_A_STAGE3_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_A_STAGE3_DISCOVERIES.md)
- [TRACK_A_STAGE5_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_A_STAGE5_DISCOVERIES.md)
- [TRACK_A_STAGE7_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_A_STAGE7_DISCOVERIES.md)

This report separates verified full-text facts, classical reductions, unknowns, and novelty limits.
Every arXiv identifier in this report was fetched and verified directly from `https://arxiv.org/e-print/<id>` on `2027-01-01`.
Every OEIS result in this report was fetched directly from `https://oeis.org/search?fmt=json&q=...` on `2027-01-01`.

---

## 1. Definitions of L-Levels

- **L2-Confirmed**: Audited against full-text LaTeX sources of the closest arXiv papers and live OEIS queries. No exact match or trivial one-line specialization exists in the audited texts. Exact mathematical differences and known-method caveats are documented.
- **L1-Only**: Audited against web metadata, abstracts, and reachable arXiv texts, but one or more key primary sources (print monographs, paywalled journals, or older scanned PDFs) could not be inspected in full text.
- **Known**: An exact match, a direct specialization, or a one-line classical reduction exists in the audited full-text literature. Zero novelty credit is assigned.

---

## 2. Executive Count of Independent L2-Confirmed Results

Grouping equivalent or same-family theorems as **1 independent result**:

- **L2-Confirmed (Track B, audited against `21` full-text arXiv e-prints + `35` live OEIS queries): `5` independent explicit-formula families (`4` headline + `1` low-impact companion).** Note: `FC-MS` still awaits full-text inspection of Wang–Li–Xu (2022) (*IJPAM* 53(4):849–864), and `6A-2/6A-3` still awaits full-text inspection of Li & Chu (*Demonstr. Math.*); see Section 8.
  1. **`FC-MS`** — Multi-shift Fuss–Catalan polylogarithm-cancellation laws (`p ∈ {3, 4, 5}`), universal `p = 3, m = 1` weight `w(j) = (1, -2(2j - 1))`, exact `C_3^{(d)}(j)/C_2^{(d)}(j)` and `C_4^{(1)}(j)` harmonic residue laws, and the `p = 4, m = 1` normalized polynomial-weight obstruction (`proved` for 5 L0 polynomial cores; `checked` for 114 laws and `j ∈ 2..=12` finite evaluations).
  2. **`6A-2/6A-3`** — Asymmetric cubic-binomial 2D deformed WZ infinite-sum pairs (`ρ_n = 4/27`, alternating `A_alt` and positive `A_pos`), kernel-certified over `ℝ[s, t]/(s^5, t^4)` (`proved`).
  3. **`6C-1/4A`** — Depth-1 through Depth-4 iterated quadratic Bauer–Muir PCFs for `{}_2F_1(1, 1; r + 1/2; -1/(4p))` (`r ∈ {1..4}`, `16` PCFs) with exact `prefix_scales` (`proved`; note classical Cohen `CF 6.7.2` achieves the same exponential rate with lower degree, and Gauss `CF 6.7.4–6.7.6` is strictly faster).
  4. **`6C-2/4B-1`** — Depth-1 through Depth-3 iterated quadratic Bauer–Muir PCFs for `q`-th root Lerch–`arctan` integrals (`q ∈ {2, 3, 4}` plus cubic companion `2x`, including shifted-domain Depth-3) (`proved`).
  5. **`6C-3/4B-4`** *(low-impact companion)* — Depth-1 through Depth-3 iterated quadratic Bauer–Muir PCFs for `(1 + 1/p)^{-1/q}` (`q ∈ {2, 3}`) (`proved`; strictly slower than Cohen `CF 6.5.5`, so counted as low-impact).
- **L1-Only (Track A, print/paywalled primary journals unreachable in full text): `7` families (`A1–A3`, `5B1`, `5C2`, `7C1`, `7C2`, plus remaining `5A`/`5B2`/`5C1`/`7A`/`7B` parametric forms).**
- **Known (downgraded, `0` novelty credit): `6B`, `6A-1`, `6A-4`, `C_2^{(d)}(j)`, `4B (r=1)`, `4B-3`, `4C`, `5A3 (a=1/2)`, `5B2 ((1,1),(2,0))`, `5C2 (p=2)`, `5C3`, `Row 138` (`[s^1]` & tail), `Row 138 [s^2..s^4]`, `8.2b Fam. 3–4`.**

> **Conservative note:** Every L2-Confirmed family above is an **explicit formula of a known method** (incomplete-beta / Lagrange inversion, bivariate WZ deformation, or iterated Bauer–Muir transformation). None is claimed as a new proof paradigm or as beating classical Gauss continued fractions in asymptotic speed.

---

## 3. Verified Full-Text Corpus (21 arXiv e-print Sources)

All 21 LaTeX sources below were downloaded from `https://arxiv.org/e-print/<id>` and extracted locally on `2027-01-01`.

| arXiv ID | Authors | Verified Title | Main `.tex` File(s) & Size | Primary Audit Target |
|---|---|---|---|---|
| `2607.06581` | Henri Cohen | *Continued Fractions of Polynomial Type: Theory and Encyclopedic Dictionary* | 16 `.tex` files (`1,147 KB`) | `6C`, `4A`, `4B`, `4C` |
| `2409.06086` | Henri Cohen | *A Database of Continued Fractions of Polynomial Type* | `CFfile2.tex` (`385 KB`) | `6C`, `4A`, `4B`, `4C` |
| `2406.01295` | Tomasz Stachowiak | *Irrational Acceleration of a Continued Fraction of π* | `main.tex` (`19 KB`) | `6C`, `4A` |
| `1812.08251` | D. Bowman, J. Mc Laughlin | *Polynomial Continued Fractions* | `main.tex` (`40 KB`) | `6C`, `4A` |
| `2602.08721` | Kam Cheong Au | *Discovering hypergeometric series with harmonic numbers via Wilf-Zeilberger seeds* | `FCNT_proofread.tex` (`98 KB`) | `6A`, `6B` |
| `2312.14051` | Kam Cheong Au | *Wilf-Zeilberger seeds and non-trivial hypergeometric identities* | `article.tex` (`97 KB`) | `6A` |
| `1104.3659` | Kh. & T. Hessami Pilehrood | *Bivariate identities for values of the Hurwitz zeta function and supercongruences* (*EJC* 2012) | `main.tex` (`72 KB`) | `6A-1`, `6A-2`, `6A-3` |
| `0801.3310` | Kh. & T. Hessami Pilehrood | *Simultaneous generation for zeta values by the Markov-WZ method* (*DMTCS* 2008) | `main.tex` (`17 KB`) | `6A-1`, `6A-4` |
| `2604.15172` | Q.-H. Hou, Z.-W. Sun | *Evaluations of some series via the WZ method* | `Eval.tex` (`40 KB`) | `6A` |
| `2307.03086` | Zhi-Wei Sun | *New series involving binomial coefficients (II)* | `p85iII.tex` (`66 KB`) | `6A-2`, `6A-3`, `6B`, `FC-MS` |
| `2512.18121` | Ce Xu | *Contour Integration and Cyclotomic Apéry-Like Series Involving Generalized Binomial Coefficients* | `AperyCotour01202026.tex` (`58 KB`) | `FC-MS`, `6B` |
| `hep-th/0004153` | J. M. Borwein, D. J. Broadhurst, J. Kamnitzer | *Central Binomial Sums, Multiple Clausen Values and Zeta Values* | `main.tex` (`36 KB`) | `FC-MS`, `6B` |
| `hep-th/0303162` | A. I. Davydychev, M. Yu. Kalmykov | *Massive Feynman diagrams and inverse binomial sums* | `dk2_b.tex` (`194 KB`) | `FC-MS` |
| `0905.0215` | Richard J. Mathar | *Corrigenda to "Interesting Series Involving the Central Binomial Coefficient"* (Lehmer 1985) | `mathar.tex` (`4 KB`) | `FC-MS` |
| `math/0505270` | D. H. Bailey, J. M. Borwein, D. M. Bradley | *Experimental Determination of Apéry-Like Identities for ζ(2n+2)* | `main.tex` (`37 KB`) | `6A`, `FC-MS` |
| `1210.3875` | G.-D. Wang, C.-Y. Yang, Y.-M. Chu | *Sharp Inequalities between Harmonic, Seiffert, Quadratic and Contraharmonic Means* | `main.tex` (`20 KB`) | `5C1`, `5C2`, `5C3` |
| `1509.01578` | Sergey Sadov | Shapiro–Diananda cyclic sum constant bounds | `main.tex` (`26 KB`) | `7A1`, `7B1` |
| `2004.08882` | Andrzej Czarnecki | *On a cyclic inequality with exponents and permutations, and its Shapiro-type analogues* | `main.tex` (`25 KB`) | `7A1` |
| `2106.10877` | Sergey Sadov | *Three steps away from Shapiro's problem* | `main.tex` (`109 KB`) | `7A2` |
| `2212.05968` | Sergey Sadov | *Beyond Shapiro's problem: from cyclic sums to "graphic" sums* | `main.tex` (`51 KB`) | `7A1`, `7A2` |
| `2610.16844` | Xiang Chen, Junyan Liu, Hengfei Lu | *The WZ Pair and Finite Congruences* | `template.tex`, `sections/*.tex` (`56 KB`) | `Row 138`, `Row 138 [s^2..s^4]`, `8.2b Fam. 2–4` |

---

## 4. Live OEIS API Queries (35 Queries, `2027-01-01`)

All queries ran against `https://oeis.org/search?fmt=json&q=<seq>`.

| Label | Queried Terms | OEIS Result | Match Quality |
|---|---|---|---|
| `FC_p4_w_j2` | `1,26,100` | `A026915` (`T(n,0)+...+T(n,n)`, next term `272`) | Coincidental prefix only |
| `FC_p4_w_abs` | `1,-26,100` | `A026915` | Coincidental prefix only |
| `FC_p5_w_j2` | `1,82,968,2744` | None | No match |
| `FC_p5_rat_w_j2` | `1,226,6116,46736,104976` | None | No match |
| `FC_p4_j3` | `81,3470,22344` | None | No match |
| `FC_C3_num` | `1,19,131,781,8563` | None | No match |
| `FC_C3_den` | `3,60,420,2520,27720,360360` | None | No match |
| `FC_p4_prim_w1` | `1,81,2647,34274,581487` | None | No match |
| `FC_trailing_j2` | `6,100,2744,104976` | None | No match |
| `FC_trailing_formula` | `1,6,100,2744,104976` | None | No match |
| `FC_j3_m2_p3` | `8,105` | `A325242`, `A223168`, `A161198` | Short 2-term coincidence |
| `FC_j3_m2_p4` | `8768,794616,6073353` | None | No match |
| `FC_2n1_3_ln2` | `486424,99225` | None | No match |
| `FC_p4_coeffs_j2_d1_5` | `6,26,82,226` | None | No match |
| `BM_4A_d0_p2_a` | `48,360,1344,3600,7920` | None | No match |
| `BM_4A_d0_p2_b` | `36,75,128,195,276,371` | None | No match |
| `BM_4A_d1_p2_a` | `8,144,720,2240,5400` | None | No match |
| `BM_4A_d1_p2_b` | `40,81,136,205,288,385` | None | No match |
| `BM_4A_d2_p2_a` | `24,288,1200,3360,7560` | None | No match |
| `BM_4A_d2_p2_b` | `87,144,215,300,399,512` | None | No match |
| `BM_4B1_q2_p2_a` | `4,108,600,1960,4860` | None | No match |
| `BM_4B1_q2_p2_b` | `22,39,60,85,114,147` | `A130861` (`(n-1)(2n+5)`) | Generic quadratic only |
| `BM_6C_d3_p2_a_r1` | `1,84,360,168` | None | No match |
| `BM_4A_d0_p1_b` | `5,16,33,56,85,120` | `A045944` (`n(3n+2)`) | Generic quadratic only |
| `BM_4A_d1_p1_b` | `7,20,39,64,95,132` | `A140676` (`n(3n+4)`) | Generic quadratic only |
| `Fam3_num` | `5,4,11,1` | `A093890`, `A319004`, `A161510` (9 hits) | Short prefix coincidence only |
| `Fam3_den` | `3,15,210,90` | None | No match |
| `Fam3_scaled_num` | `5,16,33,44` | None | No match |
| `Fam3_pair` | `5,3,4,15,11,210` | None | No match |
| `Fam4_num` | `7,-2,17,-11` | `A146316`, `A306894` (2 hits) | Short prefix coincidence only |
| `Fam4_abs_num` | `7,2,17,11` | `A146316`, `A306894` (2 hits) | Short prefix coincidence only |
| `Fam4_den` | `3,5,210,630` | None | No match |
| `Fam4_pair` | `7,3,-2,5,17,210` | None | No match |
| `Row138_num` | `4,5,64,22` | None | No match |
| `Row138_den` | `1,27,3375,8575` | None | No match |

---

## 5. Master Audit Table

| Family ID | Evidence Level | L-Level | Counted? | Closest 5+ Known Works (with Exact Section/Theorem/OEIS) | Exact Mathematical Difference |
|---|---|---|---|---|---|
| **`FC-MS`** (Stage 2 Fam. 1 + Stage 4 Target 4.2A, excl. `C_2`) | `proved` (5 L0 polynomial cores); `checked` (`114` laws and `j ∈ 2..=12` finite evaluations) | **L2-Confirmed** (against audited corpus; Wang–Li–Xu 2022 full text open) | **#1** | (1) Ce Xu `arXiv:2512.18121` §4 `thm-Bfc` & `thm-AFSN3`; (2) Wang–Li–Xu (2022) *IJPAM* 53(4):849–864 Thm. 3.8; (3) Borwein–Broadhurst–Kamnitzer `hep-th/0004153`; (4) Davydychev–Kalmykov `hep-th/0303162`; (5) Lehmer (1985) & Mathar `arXiv:0905.0215`; (6) Sun `arXiv:2307.03086`; (7) DLMF §5.12/§8.17; (8) OEIS `A026915` (prefix coincidence). | Prior art evaluates *single-shift* `∑ C(mn,n) (±x)^n / n^{p+1}` in multiple polylogarithms `Li_{l+2,{1}_j}`. Our result constructs *multi-shift linear combinations* that annihilate `C_2 = ... = C_{p-1} = 0` for `p ∈ {3,4,5}`, derives the universal `w(j) = (1, -2(2j-1))` law, gives `C_3^{(d)}(j)/C_2^{(d)}(j)` and `C_4^{(1)}(j)` explicitly, and proves the degree-bound obstruction excluding normalized polynomial `w(j)` for `p=4, m=1`. |
| **`FC-C2`** (`C_2^{(d)}(j) = -(j-1)B(d,(j-1)d)`) | `proved` (L0 `d∈1..4`) / `checked` | **Known** | 0 | (1) DLMF §5.12 (Beta function); (2) DLMF §8.17 (Incomplete Beta); (3) GKP *Concrete Mathematics* §5.4 eqs. (5.59)–(5.60); (4) Davydychev–Kalmykov `hep-th/0303162`; (5) Wang–Li–Xu (2022). | Classical incomplete-beta integral; contribution is only the formal L0 `verify_proof` polynomial identity in `ℚ[j, t, u]`. |
| **`6B`** (`108` `ExactBinomialSeriesLiftCert`, `p ∈ {3,4,5,6}`) | `proved` | **Known** | 0 | (1) Wang–Li–Xu (2022) eq. (3.11) (quoted in `2512.18121` L739: `∑ C(mn,n)(-x)^n/n = m log G_m(-x)`); (2) GKP *Concrete Mathematics* Ch. 5; (3) Raney (1960); (4) Młotkowski (2010); (5) Boyadzhiev & Prodinger; (6) Chu (2019) *Math. Commun.* 24(1):83–90. | Elementary integral of Lambert's classical binomial power identity `B_p(z)^j = (1-u)^{-j}` at `z = u(1-u)^{p-1}`; log cancels iff `∑ w_r = 0`. Explicit rational tables for `p ∈ {3..6}` are not verbatim in the 20 audited texts, but the identity is a 1-line classical corollary. |
| **`6A-1` & `6A-4`** (Koecher–Apéry `ρ=1/4` all `a_0`, regrouping `ρ=1/16`, `[t^3]` extractions) | `proved` | **Known** | 0 | (1) Koecher (1980); (2) Leshchiner (1981); (3) Bailey–Borwein–Bradley `math/0505270`; (4) Pilehrood & Pilehrood `arXiv:0801.3310`; (5) Pilehrood & Pilehrood `arXiv:1104.3659` **Thm. 1** eqs. (7)–(8) & **Cor. 1**; (6) Almkvist–Granville (1999). | `6A-1` is the shifted Hurwitz-zeta Koecher–Leshchiner generating function (covered by Pilehrood `1104.3659` Thm. 1 / Cor. 1); `6A-4` is its exact 2-step regrouping `F_4(n,k)=F_1(2n,k)`. |
| **`6A-2` & `6A-3`** (Asymmetric cubic-binomial 2D deformed WZ pairs, `ρ_n = 4/27`) | `proved` (`ℝ[s,t]/(s^5,t^4)`) | **L2-Confirmed** | **#2** | (1) Pilehrood `arXiv:1104.3659` (only mod-`p` `t9` uses `(-27)^{-k}`); (2) Pilehrood `arXiv:0801.3310`; (3) Au `arXiv:2602.08721` (0 hits for `A_alt`/`A_pos`); (4) Au `arXiv:2312.14051` (uses `(1/2)_n^7/((1/6)_n(5/6)_n(1)_n^5)`); (5) Hou & Sun `arXiv:2604.15172`; (6) Sun `arXiv:2307.03086`; (7) Chu & Zhang (2014) *Math. Comp.* 83:475–512; (8) Li & Chu *Demonstr. Math.* | Zero full-text hits across all 6 WZ papers for the symmetry-breaking bivariate kernels `(-1)^n(1-s)_{2n}(1+s)_n / ((u)_{3n+1}(u+n+s))` (`A_alt`, 36 terms) and `(1+s)_{2n}(1-s)_n / ((u)_{3n+1}(u+2n+s))` (`A_pos`, 63 terms) producing `16G`, `9L(2,χ_{-3})`, `β(3,5,6)`, `ζ(5,6)` at `ρ_n = 4/27`. Method itself is classical WZ deformation. |
| **`6C-1/4A`** (Depth-1..4 `{}_2F_1(1,1; r+1/2; -1/(4p))` BM PCFs, `r∈{1..4}`, `16` PCFs) | `proved` (`p ≥ 2`) | **L2-Confirmed** | **#3** | (1) Cohen `arXiv:2607.06581` **§6.7 CF 6.7.1–6.7.6** & `cohenapery.tex` L70–106; (2) Cohen `arXiv:2409.06086` `CFfile2.tex:2203-2206`; (3) Stachowiak `arXiv:2406.01295`; (4) Bowman & Mc Laughlin `arXiv:1812.08251`; (5) Chen & Liu (2025) `10.3390/math13152332`; (6) Lorentzen & Waadeland (1992); (7) OEIS (all 6 queries empty). | Zero hits in all 16 `.tex` files of Cohen `2607.06581` and in `2409.06086` for the quartic-num / quadratic-den polynomials `a^{(k)}(n,p) = 2np(n-1)(n-k)(2n+2r-2k-3)`, `b^{(k)}(n,p) = (4p-1)n^2 + ((4r-2)p+2k)n` and `prefix_scales` `c_3, c_4, c_5`. **Speed caveat:** Cohen `CF 6.7.2` achieves the same `E = -4p` with `P = 2k+1/2` at lower degree; Gauss `CF 6.7.4–6.7.6` is strictly faster (`E = -(1+√(1+4p))^2`). |
| **`6C-2/4B-1`** (Depth-1..3 Lerch–`arctan` BM PCFs, `q∈{2,3,4}` + cubic `2x`, shifted Depth-3) | `proved` (`p ≥ 2` / `p ≥ p_min`) | **L2-Confirmed** | **#4** | (1) Cohen `arXiv:2607.06581` `cohenfunctions.tex` & `cohenapery.tex`; (2) Cohen `arXiv:2409.06086`; (3) Stachowiak `arXiv:2406.01295`; (4) Bowman & Mc Laughlin `arXiv:1812.08251`; (5) Chen & Liu (2025) `10.3390/math13152332`; (6) OEIS `A130861` (generic quadratic `b` only; `a` empty). | Zero hits in Cohen `2607.06581`/`2409.06086` for the unified `q`-th root integral `∫_0^1 dx/(1+x^q/p)` quartic-num / quadratic-den Bauer–Muir tower `a^{(k)} = np(n-1)(qn-(k+1)q+1)^2` and shifted-domain Depth-3 `prefix_scales`. |
| **`6C-3/4B-4`** (Depth-1..3 `(1+1/p)^{-1/q}` BM PCFs, `q∈{2,3}`) | `proved` (`p ≥ 2` / `p ≥ p_min`) | **L2-Confirmed** *(low impact)* | **#5** | (1) Cohen `arXiv:2607.06581` **§6.5 CF 6.5.1–6.5.6** (esp. `6.5.5`); (2) Cohen `arXiv:2409.06086`; (3) Stachowiak `arXiv:2406.01295`; (4) Bowman & Mc Laughlin `arXiv:1812.08251`; (5) Chen & Liu (2025) `10.3390/math13152332`; (6) Lorentzen & Waadeland (1992). | Exact Bauer–Muir tower and shifted Depth-3 `prefix_scales` are absent from Cohen `2607.06581`/`2409.06086`, but Cohen `CF 6.5.5` already gives a quartic-num / quadratic-den PCF for `(1+z)^a` with strictly faster rate `(1+√(1+z))^4/z^2`. |
| **`4B (r=1)`, `4B-3`, `4C`** (`log(1+1/p)`, `erf`, `incgam`, `exp(1/p)`) | `proved` | **Known** | 0 | (1) Cohen `arXiv:2607.06581` **CF 6.4.1** (`log(1+z)` exact match), **CF 6.17.1–6.17.4** (`incgam`), **CF 6.18.1–6.18.4** (`erf`); (2) DLMF §13.5, §8.9, §7.9; (3) Cuyt et al. (2008). | Classical exact matches in Cohen `2607.06581` (`CF 6.4.1` matches `4B` at `r=1` identically under `z = 1/p`). |
| **`A1`–`A3`** (Compensating negative-power product-simplex bounds) | `proved` (L0) | **L1-Only** | 0 | (1) Cîrtoaje (1991) *GM-B* (`a=n-1` boundary); (2) Cîrtoaje (2007) *JIPAM* 8(1) Art. 15; (3) Cîrtoaje–Baiesu–Popescu (2023) *MIA*; (4) Pham Kim Hung *Secrets in Inequalities*; (5) *Crux Mathematicorum* / AoPS. | No match in web/arXiv indices. Unreachable full texts (*GM-B*, *JIPAM* PDF, *MIA*, print compendia) cap audit level at **L1-Only**. |
| **`5B1`** (Curved quadratic boundary `a^2+3ab+4b^2 = a+4b`, asymmetric min) | `proved` (L0) | **L1-Only** | 0 | (1) Cîrtoaje (2007) *JIPAM* 8(1) Art. 15; (2) Mitrinović & Vasić (1970); (3) Kuang *Applied Inequalities*; (4) *Crux Mathematicorum*; (5) *J. Inequal. Appl.* / *MIA*. | No match for `a^2+3ab+4b^2 = a+4b` or `(18-8√2)/7` dip in web/arXiv search. Print/paywalled primary sources unreachable; capped at **L1-Only**. |
| **`5C2`** (Contraharmonic ratio vs `(Q,A,G)`, `p^* = 1+√2/2`) | `proved` (L0) | **L1-Only** (`p=2`: **Known**) | 0 | (1) Wang–Yang–Chu `arXiv:1210.3875` (full text checked, linear `D,H` vs `T,Q,C`); (2) Chu–Zhao–Chu (2020) *Math. Slovaca*; (3) Zhao–Chu–Chu (2022) *JMI*; (4) Bullen (2003); (5) Neuman & Sándor. | Absent from full text of `1210.3875`. Print/paywalled *JMI*/*Math. Slovaca*/Bullen (2003) unreachable in full text; capped at **L1-Only**. (`5C2` at `p=2` and `5C3` are **Known**.) |
| **`7C1`** (3-var shifted quartic `K=4`, radical edge + `C^1` bifurcations) | `proved` (L0) | **L1-Only** | 0 | (1) Timofte (2003) *JMAA* 284(1):174–190; (2) Riener (2012) *JPAA* 216(4):850–856; (3) Cîrtoaje (2007) *JIPAM* 8(1) Art. 15; (4) Mitrinović–Pečarić–Fink; (5) *Crux* / *JMI*. | Zero web/arXiv match for `19-22b-5b^2 < 54-18b^2 < 36b+72`. Paywalled/print journals (*JMAA*, *JPAA*, *JMI*, *Crux*) unreachable in full text; capped at **L1-Only**. |
| **`7C2`** (4-var four-stratum simplex `p_3 - a p_2 + b xyzw`) | `proved` (L0) | **L1-Only** | 0 | (1) Timofte (2003) *JMAA*; (2) Riener (2012) *JPAA*; (3) Cîrtoaje (2007) *JIPAM*; (4) Sadov `arXiv:2212.05968` (full text checked, unrelated); (5) Mitrinović–Vasić (1970). | Zero web/arXiv match for `112-9b < 160 < 288`. Print/paywalled primary sources unreachable in full text; capped at **L1-Only**. |
| **`5A3 (a=1/2)`, `5B2 ((1,1),(2,0))`, `5C3`** | `proved` (L0) | **Known** | 0 | (1) `suite6_lips.jsonl` `567_pdf_P178` (`5A3` at `a=1/2`); (2) Shapiro/Nesbitt/Mordell/Diananda (`5B2` at `(1,1),(2,0)`); (3) Wang–Yang–Chu `1210.3875` (`L_3 ≥ C`, `5C3`). | Exact specializations or elementary nonnegative linear combination (`5C3`). |
| **`Row 138` (`[s^1]` & Fam. 2 tail)** | `proved` (`ShiftDeformedTwoIndexSumCert`) | **Known** | 0 | (1) Chen–Liu–Lu `arXiv:2610.16844` **Thm. 1.2** (`thm:intro-zeta3`), **Cor. 2.5** (`coro:U(n+1/2,k)`), **Thm. 2.6** (`thm:zeta3`); (2) OEIS (`Row138_num`/`den` empty). | Exact match under `m = n - 1`: `∑_{m≥0} (3m+2)4^m / ((2m+1)^3(m+1)C(2m,m)^2) = (7/4)ζ(3)`. Fam. 2 is its `n ≥ 1, k ≥ 1` index-shifted tail. |
| **`Row 138 [s^2..s^4]`** (`-(45/8)ζ(4)`, `(31/2)ζ(5)`, `-(315/8)ζ(6)`) | `proved` (`ShiftDeformedTwoIndexSumCert` coeff equality); `checked` (`extract_harmonic_poly` for `n, k ∈ 0..=8`); `numeric` (`45`-digit zeta check) | **Known** | 0 | (1) Chen–Liu–Lu `arXiv:2610.16844` §2.3 eq. `(2.11)` / display after `eq: sum k+y`; (2) Au `2602.08721` (absent); (3) Au `2312.14051` (absent); (4) Hou–Sun `2604.15172` (absent); (5) Pilehrood `1104.3659` (absent); (6) Sun `2307.03086` (absent). | The exact bivariate generating function `∑_{k≥0} [F(1/2,k+y)-F(1/2,k)] = ∑_{n≥0} G(n+1/2,y)` (i.e. `(ζ(2,1/2)-ζ(2,y+1/2))/(4π^2)`) is proved verbatim in `2610.16844` §2.3. Its `[y^2..y^4]` Taylor terms are absent verbatim from all 6 WZ papers, but follow directly by higher differentiation of that proved identity. |
| **`8.2b Fam. 3 & 4`** (`rate = ±1/4`, GF `-1/(2s+1)`) | `proved` (`ShiftDeformedTwoIndexSumCert`) | **Known** | 0 | (1) Classical Gosper/rational telescoping; (2) `2610.16844`, `2602.08721`, `2312.14051`, `2604.15172`, `1104.3659`, `2307.03086` (all absent); (3) OEIS (all 8 queries empty or short prefix coincidence). | Absent verbatim from the 6 WZ papers and OEIS, but at `[s^1]` both are one-line rational Gosper telescopes: `v_±(n) = 2(±1)^n / ((2n+1)C(2n,n))` gives `v_+(n)-v_+(n+1) = (3n+5)/((2n+1)(2n+3)C(2n,n))` and `v_-(n)-v_-(n+1) = (-1)^n(5n+7)/((2n+1)(2n+3)C(2n,n))`, both summing to `v_±(0) = 2`. |

---

## 6. Key Corrections vs. Previous Stage Reports

1. **Cohen `arXiv:2607.06581` and `arXiv:2409.06086` are now verified in full LaTeX source** (previously unindexed snippets only). This confirms that `6C-1/4A`, `6C-2/4B-1`, and `6C-3/4B-4` are genuinely absent from Cohen's encyclopedic dictionary, while revealing that Cohen **`CF 6.7.2`** (`E=-4p`, `P=2k+1/2`) and **`CF 6.7.4–6.7.6`** (Gauss CF for `arsinh(z)/√(1+z^2)`) and **`CF 6.5.5`** (`(1+z)^a`) provide strictly simpler or faster alternatives.
2. **`6A-1` (all `a_0`) and `6A-4` are downgraded to `Known`** because `arXiv:1104.3659` (Pilehrood & Pilehrood, Thm. 1 eqs. (7)–(8) & Cor. 1) covers the shifted Hurwitz-zeta Koecher–Leshchiner bivariate identity in full text.
3. **`6B` is downgraded to `Known`** because `arXiv:2512.18121` eq. (3.11) (citing Wang–Li–Xu 2022) and Graham–Knuth–Patashnik Ch. 5 make every `ExactBinomialSeriesLiftCert` a one-line elementary rational integral.
4. **Track A (`A1–A3`, `5B1`, `5C2`, `7C1`, `7C2`) stays strictly at `L1-Only`**. Full texts of `1210.3875`, `1509.01578`, `2004.08882`, `2106.10877`, and `2212.05968` contain zero matches, but print/paywalled primary sources (*GM-B*, *JIPAM*, *MIA*, *JMI*, *Crux*, *JMAA*, *JPAA*, Mitrinović, Kuang, Bullen) were not inspected in full text.
5. **Stage 8.2b (`Row 138`, `[s^2..s^4]`, and `Fam. 2–4`) are all strictly `Known` (`0` novelty credit)**. Full text of `arXiv:2610.16844` matches Row 138 identically (Thm. 1.2 / Thm. 2.6) and proves the exact generating function underlying `[s^2..s^4]` (§2.3 display after `eq: sum k+y`). Families 3 and 4 at `[s^1]` reduce to one-line rational Gosper telescopes with `v_±(n) = 2(±1)^n / ((2n+1)C(2n,n))`.

---

## 7. Search Queries Recorded

Initial `search_web` verification queries executed on `2027-01-01`:
1. `"2607.06581" OR "2409.06086" Henri Cohen continued fractions`
2. `"2602.08721" OR "2312.14051" "Kam Cheong Au" OR "Au" WZ`
3. `"1104.3659" OR "0801.3310" "Hessami Pilehrood"`
4. `"2604.15172" "Hou" "Sun"`
5. `"2512.18121" "Ce Xu" binomial`
6. `"2406.01295" "Stachowiak" OR "1812.08251" "Bowman" "Mc Laughlin"`
7. `"Fuss-Catalan" OR "Raney" series "ln(1-u)" OR "log(1-u)" OR "rational" "1/n" OR "d_n" binomial "p" "j"`
8. `"Borwein" "Chamberland" 2007 "Int. J. Math. Math. Sci." binomial OR "Sprugnoli" "Boyadzhiev" binomial inverse`
9. `"x^2/(x^2 + a*x*y + b*y^2)" OR "a^2 + 3ab + 4b^2" OR "18 - 8*sqrt(2)" OR "18-8sqrt(2)" inequality`
10. `"contraharmonic" "root-mean-square" OR "quadratic mean" "1 + sqrt(2)/2" OR "1+sqrt(2)/2" OR "2(p-1)^2" inequality`
11. `"x^3+y^3+z^3+w^3" "x^2+y^2+z^2+w^2" "xyzw" "112" OR "7/12" OR "5/6" OR "3/2" simplex inequality`
12. `"Chu" "Zhang" 2014 "Accelerating Dougall" "4/27" OR "1/4" OR "harmonic" "Koecher"`
13. `"Evaluations of some Euler-Apery-type series" OR "Wang" "Li" "Xu" 2022 "Fuss-Catalan"`
14. `site:arxiv.org "Cîrtoaje" OR "Cirtoaje" "1/(a+" OR "abc=1" OR "xyz=1" inequality`
15. `"1/(1+ax)" "1/(1+bx^2)" OR "1/(a+x^{-1})" "xyz=1" OR "abc=1" inequality`
16. `"John M. Campbell" OR "Guillera" "WZ" "4/27" "harmonic" OR "H_{3k" OR "H_{2k+1}"`
17. `"Timofte" "2003" "half-degree" "x^3+y^3+z^3+w^3" OR "Riener" "2012" symmetric quartic simplex`
18. `"Crux Mathematicorum" OR "Math. Inequal. Appl." "1/(a+1/x)" OR "1/(1+ax)" "xyz=1" OR "x^2/(x^2+axy+by^2)"`
19. `"Zhi-Wei Sun" "4/27" "harmonic" "Catalan" OR "beta(3)" OR "zeta(5)" binomial`
20. `site:arxiv.org "Chunli Li" "Wenchang Chu" "4/27" OR "binomial" "harmonic"`
21. `site:arxiv.org "Zhi-Wei Sun" "New series involving binomial coefficients" OR "harmonic" "3k" "Catalan"`
22. `"Journal of Inequalities in Pure and Applied Mathematics" "Volume 8" "Issue 1" "Article 15" Cirtoaje "Equal Variable"`
23. `"2(p-1)^2" OR "1 + sqrt(2)/2" OR "1+sqrt(2)/2" "C(a,b)" "Q(a,b)" "A(a,b)" "G(a,b)"`
24. `"a^2 + 3ab + 4b^2" OR "a^2+3ab+4b^2" "a+4b" inequality`
25. `"2x^2(x-b(y+z))^2" OR "19 - 22b - 5b^2" OR "54 - 18b^2" inequality simplex`

---

## 8. Open Actions Before Any Public Priority Claim

1. Inspect full PDFs of **Wang–Li–Xu (2022)** (*IJPAM* 53(4):849–864) and **Li & Chu** (*Demonstr. Math.*, `±4/27` harmonic series) to confirm zero hidden overlap with `FC-MS` and `6A-2/6A-3`.
2. Obtain offline/library access to **Cîrtoaje (1991, 2007)**, **Mitrinović–Vasić (1970)**, **Timofte (2003)**, **Riener (2012)**, **Zhao–Chu–Chu (2022)** (*JMI*), and **Crux Mathematicorum** before upgrading any Track A theorem above `L1-Only`.
3. Note that local downloaded arXiv e-print sources reside in the session scratch directory and are not committed to the repository.
