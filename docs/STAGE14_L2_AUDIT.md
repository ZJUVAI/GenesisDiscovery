# Stage 14 L2 Full-Text arXiv and Live OEIS Literature Audit

Audit date: `2027-01-02` (UTC).
Scope: Independent L2 literature audit of all `18` headline Stage 14 Track B families (`10` Lane 14A + `1` Lane 14B + `7` Lane 14C full generalized-Raney series lifts), plus `3` classical Lane 14B Abel component reductions (`Known`), `9` Lane 14C end-to-end full generalized-Raney upgrades (`14C-U1..U9`), `2` uncounted Lane 14A $E = 0$ superlinear-saddle obstructions, and `2` remaining Lane 14B `numeric` leads, from:
- [TRACK_B_STAGE14_DISCOVERIES.md](file:///data/user/GenesisDiscovery/docs/TRACK_B_STAGE14_DISCOVERIES.md)
- [track_b_stage14.json](file:///data/user/GenesisDiscovery/results/stage14/track_b_stage14.json)
- [CONSOLIDATED_L2_REGISTRY.md](file:///data/user/GenesisDiscovery/docs/CONSOLIDATED_L2_REGISTRY.md)

Cumulative baseline from Stage 13 ([CONSOLIDATED_L2_REGISTRY.md](file:///data/user/GenesisDiscovery/docs/CONSOLIDATED_L2_REGISTRY.md)):
- **`38` `L2-Confirmed` families (`6` unqualified + `32` corpus-qualified)** across Stages 8–12 (Stage 13 added `0` new families).
- **`8` conservative collapsed method-families** (`5` unqualified + `3` corpus-qualified).

Verification protocol:
- **`30` unique Track B arXiv e-prints (`51` `.tex` files, `3,335,976` bytes total)** were searched in full LaTeX source (`22` cached from Stage 12 + `8` newly fetched from `https://arxiv.org/e-print/<id>` with HTTP `200`). One misindexed download (`2212.10323`, an unrelated ensemble filter paper) was detected, deleted, and replaced by the correct paper (`2212.09965`).
- **`78` live OEIS JSON API queries** (`40` Lane 14A + `4` Lane 14A obstructions + `6` Lane 14B + `28` Lane 14C) were executed against `https://oeis.org/search?fmt=json&q=...` on `2027-01-02` (`78` zero-hit, `0` non-zero hits, `0` errors). Two separate control queries (`A000984` and `A001450`) confirmed that the live API endpoint returns valid JSON matches.
- Exact symbolic and numerical equivalence checks (`sympy` + `mpmath`) compared `14B-1` (`9D-008` doc) against Table 1 of Levrie & Campbell (`arXiv:2212.09965`).
- Paywalled or challenge-gated journal papers (Chu–Zhang 2014, Li–Chu 2025/2026, Chu 2018, Wang–Li–Xu 2022) were not accessed or bypassed.
- No Rust source files were modified.

---

## 1. L-Level Definitions

- **L2-Confirmed (unqualified)**: `EvidenceLevel::Proved` within the stated verifier scope, absent from all audited full-text arXiv e-prints and live OEIS queries, with no uninspected primary journal covering the general method.
- **L2-Confirmed (corpus-qualified)**: `EvidenceLevel::Proved` within the stated verifier scope, absent from all audited full-text arXiv e-prints and live OEIS queries, but one or more primary journal papers covering the general method could not be inspected in full text without bypassing paywalls or challenges.
- **Known / Known-Equivalent**: Exact match (up to parameter substitution, shift, or equivalence scaling), direct specialization, or one-line classical reduction (such as Abel summation or Gosper telescoping) to a published formula. Zero novelty credit is assigned.

---

## 2. Executive Summary

### 2.1 Stage 14 Audit Counts (`18` Headline Families Audited)

- **New unqualified `L2-Confirmed`**: **`0`**
- **New corpus-qualified `L2-Confirmed`**: **`17`** (`10` Lane 14A + `0` Lane 14B + `7` Lane 14C)
- **Total new Stage 14 `L2-Confirmed`**: **`17`**
- **Headline downgrade to `Known-Equivalent` (`0` novelty credit)**: **`1`** (`14B-1` / `9D-008` doc — exact 1-line Gosper telescope to the classical Lupaș 2000 / Hessami Pilehrood 2010 rate-`1/4` Catalan series printed in Levrie & Campbell `arXiv:2212.09965` Table 1)
- **Additional `0`-credit items (reported separately, NOT in headline `18`)**:
  - `3` Lane 14B classical Abel component reductions (`9D-008` audit/`9D-011`, `9D-020` audit/`9D-023`, `9D-020` doc): confirmed **`Known`** (`0` credit; Rust kernel verifies component identities only, not infinite-series Abel boundary limits or Euler's `-2\ln(2)^2` sum).
  - `9` Lane 14C end-to-end full generalized-Raney series upgrades (`14C-U1..U9`): upgrades of existing Stage 11C/12C `(P, Q)` polynomial cores (`0` new family count credit; strictly not double-counted; no residue-class projection to $\sum \binom{Pn}{Qn} z^n$ verified).
  - `2` Lane 14A $E = 0$ superlinear-saddle obstructions (`14A-OBS-1`, `14A-OBS-2`): algebraic WZ only (`0` credit).
  - `2` Lane 14B remaining `numeric` leads (`9D-019`, `9C-077`): unchanged `L1-Only` (`0` credit).
- Check on headline families: `0 + 17 + 1 = 18`.

### 2.2 Cumulative Counts (Stages 8–14)

| Metric | Stages 8–13 Baseline | Stage 14 Delta | Cumulative (Stages 8–14) |
|---|---:|---:|---:|
| Unqualified `L2-Confirmed` | `6` | `0` | **`6`** |
| Corpus-qualified `L2-Confirmed` | `32` | `+17` | **`49`** |
| **Total `L2-Confirmed` families** | **`38`** | **`+17`** | **`55`** |
| Collapsed method-families | `8` (`5` unqual. + `3` qual.) | `+1` qual. | **`9`** (`5` unqual. + `4` qual.) |
| Stage 14 `Known` / `Known-Equivalent` (`0` credit) | — | `1` headline + `3` Abel | — |
| Stage 14 upgrades of existing `11C`/`12C` (`0` new families) | — | `9` (`14C-U1..U9`) | — |

The cumulative total of **`55`** `L2-Confirmed` families is **`+30`** above the `PLAN.md` target of `>= 25`.

---

## 3. Critical Finding: Downgrade of `14B-1` (`9D-008` doc) to `Known-Equivalent`

`14B-1` (`9D-008` Stage 9 doc table) is a valid `EvidenceLevel::Proved` promotion from `numeric` that closes Stage 9 leads `9D-008` (doc), `9D-004`, and `9D-006` without literature lookup. However, full-text inspection of Levrie & Campbell (`arXiv:2212.09965`, `AccelerationV30.tex:112-114`, Table 1, row 1, labeled `% \label{LupasG}`) proves that **`14B-1` reduces in one Gosper step to a known classical series**:

$$s_{\text{LC}}(m) = \frac{1}{8} \frac{16^m (6m - 1)}{m^2 (2m - 1) \binom{4m}{2m} \binom{2m}{m}}, \qquad \sum_{m \ge 1} s_{\text{LC}}(m) = G.$$

Levrie & Campbell attribute this series to Lupaș (2000), *Formulae for some classical constants*, RoGer 2000–Brașov, pp. 70–76, and Hessami Pilehrood & Hessami Pilehrood (2010), *Series acceleration formulae for beta values*, *DMTCS* 12(2):223–236.

Exact symbolic and numerical verification confirms (with $T(m) = \frac{16^m}{\binom{4m}{2m}\binom{2m}{m}}$):
1. `14B-1`'s underlying WZ series satisfies $G_{\text{cat}}(m-1, 0) = \frac{12m - 2}{4 m^2 (2m - 1)} T(m) = 4\,s_{\text{LC}}(m)$ identically for all $m \ge 1$.
2. `14B-1` satisfies the one-line exact Gosper telescope
   $$\text{9D-008}_{\text{doc}}(m) + 2\,s_{\text{LC}}(m) = H(m) - H(m-1), \qquad H(m) = -\frac{2m-1}{2m+1} T(m), \quad H(0) = 1,$$
   giving $\sum_{m \ge 1} \text{9D-008}_{\text{doc}}(m) = -1 - 2G$.
3. Exact checks pass for $m = 1..5$ (`k=1`: `-28/9 + 5/3 = -13/9`; `k=2`: `-32/525 + 44/315 = 124/1575`; `k=3`: `13568/72765 + 1088/51975 = 8384/40425`; `k=4`: `198656/2027025 + 5888/1576575 = 1443584/14189175`; `k=5`: `29949952/800224425 + 475136/654729075 = 274776064/7202019825`), matching the cleared polynomial identity in [track_b_stage14.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/track_b_stage14.rs#L2168-L2172).
4. Numerical partial sums over $1 \le m \le 99$ give $\sum s_{\text{LC}}(m) = 0.9159655941772190150546035 = G$ and $\sum \text{9D-008}_{\text{doc}}(m) = -2.831931188354438030109207 = -1 - 2G$.

Verdict: **`14B-1` is downgraded to `Known-Equivalent` (`0` L2 novelty credit).**

The three other Stage 9 harmonic leads (`9D-008` audit/`9D-011`, `9D-020` audit/`9D-023`, `9D-020` doc) are one-line Abel summation reductions to classical Apéry (1979), $\arcsin(1/2)^2$, and Euler $\ln(2)^2$ series, respectively. For all three, the Rust kernel verifies component identities only (`L0 PolyIdentity` plus `verify::wz::Proof::check` for Apéry and $\pi^2/18$, and `L0 PolyIdentity` only for `9D-020` doc); the analytic Abel boundary limits and Euler's `-2\ln(2)^2` infinite-series sum are `Checked` externally. All three remain **`Known` (`0` novelty credit)**.

---

## 4. Full-Text arXiv Corpus Log (`30` Unique E-Prints, `51` `.tex` Files, `3,335,976` Bytes)

All `30` e-prints were scanned with exact regex patterns for Lane 14A rates/terms/shift markers, Lane 14B Catalan polynomials/targets/Abel leads, and Lane 14C binomial pairs/log coefficients/primitive integer weights/`z0` values.

### 4.1 Eight Newly Fetched arXiv E-Prints (HTTP `200`, `2027-01-02`)

| arXiv ID | Authors & Title | `.tex` | Bytes | Audit Finding |
|---|---|---:|---:|---|
| `1611.04385` | Jesús Guillera, *Dougall's $_5F_4$ sum and the WZ-algorithm* (incl. 2019 Addendum) | 1 | 20,523 | Proves Chu–Zhang (2014) Examples 42, 45, 50, 53 and Chu (2018) Example 14 (`(3,0,1,1,1)`). All examples evaluate at fixed `s = 0` (`Omega`/`Phi`). `0` hits for `14A-1..10`, `14B-1`, or `14C-1..7`. Note: Example 53 uses `(3,1,1,1,3)` with `e = 3n` (rate `+27/64`); our `14A-OBS-1` fixes `e` (`0*n`). |
| `2104.01599` | Xiaojing Chen & Wenchang Chu, *Triplicate Dual Series of Dougall–Dixon Theorem* | 1 | 79,310 | `0` hits across all Stage 14 patterns. |
| `2212.09965` | Paul Levrie & John M. Campbell, *Series acceleration formulas obtained from experimentally discovered hypergeometric recursions* | 1 | 47,056 | **EXACT MATCH (downgrade)**: Table 1 row 1 (`AccelerationV30.tex:112-114`, `% \label{LupasG}`) publishes $s_{\text{LC}}(m) = \frac{1}{8}\frac{16^m(6m-1)}{m^2(2m-1)\binom{4m}{2m}\binom{2m}{m}} = G$, giving `14B-1` via a 1-line Gosper telescope (`Known-Equivalent`, `0` credit). Also prints related `1/4`-rate `C(4n,2n)^2 C(2n,n)` series (`L115`) and `6n+5` $\pi$ series (`L340`). `0` hits for `14A-1..10` and `14C-1..7`. |
| `2306.02641` | Chuanan Wei, *On some conjectural series containing binomial coefficients and harmonic numbers* | 1 | 27,043 | `9` unrelated $\binom{2k}{k}\binom{4k}{2k}/x^k$ identities (`x in {-192, -4032, 72, 576}`). `0` hits for `14A-1..10`, `14B-1`, or `14C-1..7`. |
| `2503.00570` | Jesús Guillera, *The WZ method and flawless WZ pairs* | 1 | 20,123 | `0` hits across all Stage 14 patterns. |
| `1104.1994` | Jesús Guillera, *More hypergeometric identities related to Ramanujan-type series* | 1 | 40,434 | `1` shift-marker hit (`L97`: Ramanujan `1/pi` `(1/2)^3/1^3` at `1/64`, unrelated to `14A-1..10`). `0` hits for `14A`, `14B-1`, `14C`. |
| `1207.3139` | F. M. S. Lima, *Rapidly converging Ramanujan-type series for Catalan's constant* | 1 | 27,254 | `2` unrelated `C(4n,2n)^2 C(2n,n)` hits (`L77, L263`) and `1` unrelated `f(1/2) = 4G` hit (`L209`, for `(3n+2) 8^n / ((2n+1)^3 C(2n,n)^3)`). `0` hits for `14B-1`, `14A`, `14C`. |
| `1504.07944` | Kh. Hessami Pilehrood & T. Hessami Pilehrood, *Jacobi polynomials and congruences involving some higher-order Catalan numbers and binomial coefficients* | 1 | 100,329 | `0` hits across all Stage 14 patterns. |

### 4.2 Twenty-Two Cached Track B arXiv E-Prints (Reused from Stage 12)

| arXiv ID | `.tex` | Bytes | Stage 14 Hits & Assessment |
|---|---:|---:|---|
| `0801.3310` | 1 | 18,247 | `0` hits. |
| `0905.0215` | 1 | 4,251 | `0` hits. |
| `1104.3659` | 1 | 72,508 | `1` unrelated `C(4n,2n)^2 C(2n,n)` hit (`L631`: alternating `-1/4` rate `256^n(40n^2-24n+3)`). `0` hits for `14A`, `14B-1`, `14C`. |
| `1812.08251` | 1 | 40,294 | `0` hits. |
| `1906.11991` | 1 | 57,933 | `0` hits. |
| `1909.02943` | 1 | 77,705 | `0` hits. |
| `2303.09318` | 1 | 128,355 | `0` hits. |
| `2307.03086` | 1 | 67,646 | `3` unrelated `(4n+1)(4n+3) C(4n,n)` hits (`L595, 599, 604`) + `2` unrelated `C(4k,k)/16^k` hits (`L662, 669`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2308.02567` | 1 | 100,129 | `0` hits. |
| `2308.11829` | 2 | 137,053 | `1` unrelated `16384` hit (`main.tex:374`, J-fraction for `zeta(7)-4zeta(3)+4`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2312.14051` | 1 | 99,402 | `2` unrelated `6n+5` hits (`article.tex:608, 611`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2406.01295` | 1 | 19,898 | `1` unrelated `81(4k+1)(4k+3)(4k+5)` hit (`L385`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2409.06086` | 1 | 394,979 | `11` unrelated `19683` series-expansion denominators + `3` unrelated `27/64` terms. `0` hits for `14A`, `14B-1`, `14C`. |
| `2512.18121` | 1 | 59,114 | Single-shift $Q = 1$ only (`1` shift-marker hit `L539`: Lerch definition `phi(s;x)`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2602.08721` | 1 | 100,510 | `1` unrelated `6n+5` hit (`L945`) + `1` unrelated `9n^2+4` hit (`L1083`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2604.15172` | 1 | 40,901 | `1` unrelated `(6k+5)` hit (`Eval.tex:304`). `0` hits for `14A`, `14B-1`, `14C`. |
| `2607.06581` | 16 | 1,174,723 | Unrelated substring hits: `22` `19683` denominators, `6` `9765625` CF numerators ($5^{10}$), `2` `27/64`, `12` `6k+5`, `2` `(4n+1)(4n+3)`, `19` `4G`, `1` `1938` CF numerator (`cohenconstants.tex:12150`), `1` `9n^2+4`. `0` matches for `14A-1..10`, `14B-1`, or `14C-1..7`. |
| `2610.16844` | 6 | 58,384 | `0` hits. |
| `hep-th/0004153` | 1 | 37,335 | `0` hits. |
| `hep-th/0303162` | 1 | 198,707 | `0` hits. |
| `math/0402462` | 1 | 47,676 | `0` hits. |
| `math/0505270` | 1 | 38,154 | `1` unrelated `45/16384` coefficient (`L463`). `0` hits for `14A`, `14B-1`, `14C`. |

### 4.3 Uninspected Paywalled / Challenge-Gated Primary Journals (Corpus-Qualification Basis)

1. **W. Chu & W. Zhang (2014)**, *Accelerating Dougall's $_5F_4$-sum and infinite series involving $\pi$*, *Math. Comp.* 83(285):475–512 (`10.1090/S0025-5718-2013-02701-9`, HTTP `403`). Keeps **`14A-1..10`** corpus-qualified (in addition to `6A-2/6A-3`, `11B-1..5`, `12B-1..9`).
2. **C. Li & W. Chu (2025/2026)**, *Series of convergence ratios "$\pm 4/27$" containing harmonic numbers*, *Demonstr. Math.* 59(1), 20250278 (`10.1515/dema-2025-0278`, HTTP `202` HTML challenge). Keeps **`14A-1..10`** corpus-qualified (harmonic-number WZ shift series).
3. **W. Chu (2018)**, *$q$-series reciprocities and further $\pi$ formulae*, *Kodai Math. J.* 41:512–530 (cited in Guillera `1611.04385` Addendum; not inspected in full text). Noted alongside Chu–Zhang (2014) for **`14A-1..10`**.
4. **Y. Wang, Y. Li & C. Xu (2022)**, *Evaluations of some Euler–Apéry-type series*, *IJPAM* 53(4):849–864 (`10.1007/s13226-021-00191-9`, Springer paywall/cookie redirect), plus full generalized-Raney literature check for non-integer-indexed sums $\sum_{m \ge 0} \binom{Pm/Q}{m} \cdots$. Keeps **`14C-1..7`** corpus-qualified (in addition to `FC-MS`, `11C-1..9`, `12C-1..7`).

---

## 5. Live OEIS JSON API Query Log (`78` Audit Queries + `2` Control Queries, `2027-01-02`)

Summary: **`78/78` audit queries returned `0` hits (`0` errors)**. Two sanity-check controls confirmed live JSON hit retrieval:
- Control `1,2,6,20,70,252` -> `A000984` (central binomial coefficients, `83,607` bytes returned).
- Control `1,10,210,5005,125970,3268760` -> `A001450` ($\binom{5n}{2n}$, `4,472` bytes returned).

All sequences below were copied verbatim (absolute values) from [track_b_stage14.json](file:///data/user/GenesisDiscovery/results/stage14/track_b_stage14.json).

### 5.1 Lane 14A (`40` Family Queries + `4` Obstruction Queries, `44/44` Zero-Hit)

| Label | Query String (first 4 terms, truncated display only where > 70 chars) | Hits | Top Match |
|---|---|---:|---|
| `14A-1:s1_num` | `8419,29408559104,1052163908304896,45861141293832154906624` | `0` | — |
| `14A-1:s1_den` | `3375,41601569625,3054704489211375,227115567971731528013925` | `0` | — |
| `14A-1:s2_num` | `180224,60372188217344,250864618116298571776,69450577302810938293917707...` | `0` | — |
| `14A-1:s2_den` | `16875,48049812916875,779728594393649525625,760017958207404981811678923...` | `0` | — |
| `14A-2:s1_num` | `629,37728256,16675411853312,27292347829638397952` | `0` | — |
| `14A-2:s1_den` | `495,158991525,148916163921525,419662276616645387325` | `0` | — |
| `14A-2:s2_num` | `459776,34747164296192,7919236103989698072936448,1731212407179645008654...` | `0` | — |
| `14A-2:s2_den` | `63525,80248587370875,74666747060951192142620625,5806036035661509555154...` | `0` | — |
| `14A-3:s1_num` | `239,611763,9287757243,161129833244631` | `0` | — |
| `14A-3:s1_den` | `160,1724800,54508854400,1619785117350400` | `0` | — |
| `14A-3:s2_num` | `64493,299503267571,153642934851866169,2743053378600218667468867` | `0` | — |
| `14A-3:s2_den` | `8960,469614745600,959411184892160000,60580866581086394583040000` | `0` | — |
| `14A-4:s1_num` | `68879,108141084672,445370982464646807552,17147847511121252853999049113...` | `0` | — |
| `14A-4:s1_den` | `60775,757017536275,6776267226372714945875,4525449619508713958786085509...` | `0` | — |
| `14A-4:s2_num` | `44656001024,33676192830406594691072,8106660626029137736122934699390184...` | `0` | — |
| `14A-4:s2_den` | `5171040875,126523173426932545388125,1288191604723621704839312439554512...` | `0` | — |
| `14A-5:s1_num` | `478067,4451626385408,4805131134332995371008,93101499542138723145399503...` | `0` | — |
| `14A-5:s1_den` | `165375,7030665266625,17150603531046087927825,6194982233823347002692899...` | `0` | — |
| `14A-5:s2_num` | `197066752,88243307937857536,4148207120529566618467262529536,2276724312...` | `0` | — |
| `14A-5:s2_den` | `17364375,105565438978374375,28696330229799043935681240808125,279555451...` | `0` | — |
| `14A-6:s1_num` | `166393,8966561792,10883511644378365952,177829422487806905679872` | `0` | — |
| `14A-6:s1_den` | `121275,39399284925,112554160930143407475,3483629836895681467619625` | `0` | — |
| `14A-6:s2_num` | `1038149632,406249148825862084608,57414952221887491467685848558862336,1...` | `0` | — |
| `14A-6:s2_den` | `140072625,1226163087206304872625,1026492471809317048885435616932276875...` | `0` | — |
| `14A-7:s1_num` | `9301,2058213,10637078792481,1305107664472449` | `0` | — |
| `14A-7:s1_den` | `5600,6166160,73626596243200,16997805418048000` | `0` | — |
| `14A-7:s2_num` | `25807301,361648705735147,78443404455542328397017,214896297402979301932...` | `0` | — |
| `14A-7:s2_den` | `3449600,772281449139200,977110751307845073920000,350363356479698841413...` | `0` | — |
| `14A-8:s1_num` | `4564747,429603780409950208,363532209543003912292794368,328461976723169...` | `0` | — |
| `14A-8:s1_den` | `1488375,733502276601719625,1475146796891907267337584375,26131719176231...` | `0` | — |
| `14A-8:s2_num` | `5425332224,7120971744579467268325376,185193845727500098867687194133098...` | `0` | — |
| `14A-8:s2_den` | `468838125,10672117045996400744124375,214734313014924543508839819498553...` | `0` | — |
| `14A-9:s1_num` | `15118687,16339772649766912,380514030993464755241353216,177031691576857...` | `0` | — |
| `14A-9:s1_den` | `10392525,82648470976446375,4732658291365202062148909625,43621390725967...` | `0` | — |
| `14A-9:s2_num` | `1139125421867008,22799865307963763190993805901824,38239159373040175632...` | `0` | — |
| `14A-9:s2_den` | `151206406225875,96596744006487862030869015665625,130292128624620999555...` | `0` | — |
| `14A-10:s1_num` | `9943,2107150443,39967606366000749,6104418665460050903661` | `0` | — |
| `14A-10:s1_den` | `5600,7152745600,327331042271833600,98473962851683641376000` | `0` | — |
| `14A-10:s2_num` | `1713752883,42288517955546839539,4972741280462859938363763756196389,291...` | `0` | — |
| `14A-10:s2_den` | `224224000,123402852757952768000,114197170733045136821331153786880000,4...` | `0` | — |
| `14A-OBS-1:s1_num` | `95,21632,5279055872,5800084897792` | `0` | — |
| `14A-OBS-1:s1_den` | `27,42875,41601569625,152331080776875` | `0` | — |
| `14A-OBS-2:s1_num` | `2503,491884544,23500718866432,440494044901015552` | `0` | — |
| `14A-OBS-2:s1_den` | `675,1260653625,290266037436375,21836775567922189875` | `0` | — |

### 5.2 Lane 14B (`6` Queries, `6/6` Zero-Hit)

| Label | Query String | Hits | Top Match |
|---|---|---:|---|
| `14B-1:g_cat_num` | `10,88,2176,11776,950272,655360` | `0` | — |
| `14B-1:g_cat_den` | `3,315,51975,1576575,654729075,2208619413` | `0` | — |
| `14B-1:9D008_doc_num` | `28,32,13568,198656,29949952` | `0` | — |
| `14B-1:9D008_doc_den` | `9,525,72765,2027025,800224425` | `0` | — |
| `14B-1:s_levrie_num` | `5,22,544,2944,237568` | `0` | — |
| `14B-1:s_levrie_den` | `6,315,51975,1576575,654729075` | `0` | — |

*(Note: zero-hit OEIS status for `s_levrie` does not confer novelty because `s_levrie` appears verbatim in `arXiv:2212.09965` Table 1.)*

### 5.3 Lane 14C Brand-New `(P, Q)` Full Generalized Raney Series Families (`28` Queries, `28/28` Zero-Hit)

*(Scope disclosure: `verify_exact_nonunit_binomial_series_lift` proves the **full generalized Raney infinite series** $\sum_{m \ge 0} \binom{Pm/Q}{m} \sum_i w_i w_0^{m + Q d_i} / (m + Q d_i)^p = \text{rational} + C_p \ln(1 - u_0)$ summing over **all** $m \ge 0$, where only the residue class $m = Q n$ equals $\binom{Pn}{Qn} z_0^n$; no residue-class projection is verified.)*

| Label | Query String (truncated display only where > 70 chars) | Hits | Top Match |
|---|---|---:|---|
| `14C-1:binom_seq` | `1,330,319770,354817320,416714805914,505037289962205` | `0` | — |
| `14C-1:p3_pure_weights` | `12537221117051,99504160247225778,125174759883601975560` | `0` | — |
| `14C-1:p4_pure_weights` | `20777653760621080235443266509496837674480,5055861419738827354478262368...` | `0` | — |
| `14C-1:log_coeff_nums` | `6951097,101923710943208352933100743743,5149424768692734127958102340280...` | `0` | — |
| `14C-2:binom_seq` | `1,462,646646,1037158320,1761039350070,3085851035479212` | `0` | — |
| `14C-2:p3_pure_weights` | `13808936883399,158011512620555594,287152674937117570800` | `0` | — |
| `14C-2:p4_pure_weights` | `303508282032797927253676799447667538587,106314937985242613978387890300...` | `0` | — |
| `14C-2:log_coeff_nums` | `62189069,311770895189648765379798118807,176573547902380260589523695345...` | `0` | — |
| `14C-3:binom_seq` | `1,792,1961256,5567902560,16735679449896,51915437974328292` | `0` | — |
| `14C-3:p3_pure_weights` | `271016531187,5480066577550762,17620545892004179200` | `0` | — |
| `14C-3:p4_pure_weights` | `9048778875809385585714836093196881178936111,55952849686012469675226421...` | `0` | — |
| `14C-3:log_coeff_nums` | `14843534,32213630232607850361982006331,9866792855682238045009308802448...` | `0` | — |
| `14C-4:binom_seq` | `1,78,14950,3262623,752538150,179013799328` | `0` | — |
| `14C-4:p3_pure_weights` | `715136965917447,1138170003922323550,282844589899526374482` | `0` | — |
| `14C-4:p4_pure_weights` | `99631132949594207861448086234099797462913612702811,4909261864276900581...` | `0` | — |
| `14C-4:log_coeff_nums` | `1882306813,1428648142937442288172002108349438481,175716330636505918077...` | `0` | — |
| `14C-5:binom_seq` | `1,286,230230,211915132,206379406870,207374699821536` | `0` | — |
| `14C-5:p3_pure_weights` | `155733933415925,1030647219645246070,1076809589553343827132` | `0` | — |
| `14C-5:p4_pure_weights` | `347233543478374445845201174606072664596816058449850,706543526073014782...` | `0` | — |
| `14C-5:log_coeff_nums` | `346745647,1881829120761405865843785351680198057,6086260595025482252174...` | `0` | — |
| `14C-6:binom_seq` | `1,715,1562275,3910797436,10363194502115,28339603908273840` | `0` | — |
| `14C-6:p3_pure_weights` | `25452992685338185,454920865295329395050,1290528560906547587228016` | `0` | — |
| `14C-6:p4_pure_weights` | `2893037850983196193200585513527990586529180419045,15834877476830777739...` | `0` | — |
| `14C-6:log_coeff_nums` | `511780453,40772419881938894959607634644326464409,830029394423837677169...` | `0` | — |
| `14C-7:binom_seq` | `1,1287,5311735,25140840660,125994627894135,651687674221131912` | `0` | — |
| `14C-7:p3_pure_weights` | `9119169800141445,307058920902332900158,1645585424468891416893672` | `0` | — |
| `14C-7:p4_pure_weights` | `24434690202236439280258687445339644426935086562315,2514133680253001588...` | `0` | — |
| `14C-7:log_coeff_nums` | `7105916047,15994188950807985483325091044819235873,76353918952174174041...` | `0` | — |

---

## 6. Per-Family Verdict Table (`18` Headline Families + Separate Non-Double-Counted Items)

| ID | Description & Rate / Curve | `EvidenceLevel` | `L-Level` | Count | Exact Caveats & Paywalled Disclosures |
|---|---|---|---|---:|---|
| `14A-1` | `Dougall (4,1,1,1)` at `(1, 1/2, 1/2, 1/2)`, $\delta=0$, `+16384/19683`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#1** | `0` hits in `30` arXiv + `4/4` OEIS. Positive orders only ($a=0$ excluded). Pending Chu–Zhang (2014), Li–Chu (2025/2026), Chu (2018). |
| `14A-2` | `Dougall (4,1,1,1)` at `(1, 3/4, 1/4, 1/2)`, $\delta=1/4$, `+16384/19683`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#2** | Same as `14A-1`. |
| `14A-3` | `Dougall (4,1,1,1)` at `(1, 2/3, 1/3, 1/2)`, $\delta=1/3$, `+16384/19683`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#3** | Same as `14A-1`. |
| `14A-4` | `Dougall (4,1,1,1)` at `(1, 5/6, 1/6, 1/2)`, $\delta=1/6$, `+16384/19683`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#4** | Same as `14A-1`. |
| `14A-5` | Asymmetric `Dougall (5,2,1,1)` at `(1, 1/2, 1/2, 1/2)`, $\delta=0$, `+3125/4096`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#5** | Same as `14A-1`. |
| `14A-6` | Asymmetric `Dougall (5,2,1,1)` at `(1, 3/4, 1/4, 1/2)`, $\delta=1/4$, `+3125/4096`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#6** | Same as `14A-1`. |
| `14A-7` | Asymmetric `Dougall (5,2,1,1)` at `(1, 2/3, 1/3, 1/2)`, $\delta=1/3$, `+3125/4096`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#7** | Same as `14A-1`. |
| `14A-8` | `Dixon (6,1,1)` at `(1, 1/2, 1/2)`, $\delta=0$, `+7077888/9765625`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#8** | Same as `14A-1`. |
| `14A-9` | `Dixon (6,1,1)` at `(1, 3/4, 1/4)`, $\delta=1/4$, `+7077888/9765625`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#9** | Same as `14A-1`. |
| `14A-10` | `Dixon (6,1,1)` at `(1, 2/3, 1/3)`, $\delta=1/3$, `+7077888/9765625`, orders `1..=4` | `proved` (`8/8` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#10** | Same as `14A-1`. |
| `14B-1` | `9D-008` (doc): $\sum_{m\ge 1} \frac{16^m(6m^3-11m^2-4m+2)}{m^2(2m+1)\binom{4m}{2m}\binom{2m}{m}} = -1 - 2G$ | `proved` components (`12/12` mut.; tail limit & `4G` external) | **`Known-Equivalent`** | **`0`** | **Downgraded**: 1-line Gosper telescope to $s_{\text{LC}}(m) = \frac{1}{8}\frac{16^m(6m-1)}{m^2(2m-1)\binom{4m}{2m}\binom{2m}{m}} = G$ in Levrie & Campbell `arXiv:2212.09965` Table 1 (Lupaș 2000; Hessami Pilehrood 2010). |
| `14C-1` | Full gen. Raney `(11, 4)` ($\binom{11m/4}{m}$, $m \ge 0$; $m=4n \mapsto \binom{11n}{4n}$), $u^4(1-u)^7$, `u0=1/8`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#11** | `0` hits in `30` arXiv + `4/4` OEIS. End-to-end full generalized-Raney series lift (`>=24`-digit dyadic check; no residue-class projection). Pending Wang–Li–Xu (2022) & full generalized-Raney literature check. |
| `14C-2` | Full gen. Raney `(11, 5)` ($\binom{11m/5}{m}$, $m \ge 0$; $m=5n \mapsto \binom{11n}{5n}$), $u^5(1-u)^6$, `u0=1/8`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#12** | Same as `14C-1`. |
| `14C-3` | Full gen. Raney `(12, 5)` ($\binom{12m/5}{m}$, $m \ge 0$; $m=5n \mapsto \binom{12n}{5n}$), $u^5(1-u)^7$, `u0=1/8`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#13** | Same as `14C-1`. |
| `14C-4` | Full gen. Raney `(13, 2)` ($\binom{13m/2}{m}$, $m \ge 0$; $m=2n \mapsto \binom{13n}{2n}$), $u^2(1-u)^{11}$, `u0=1/16`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#14** | Same as `14C-1`. |
| `14C-5` | Full gen. Raney `(13, 3)` ($\binom{13m/3}{m}$, $m \ge 0$; $m=3n \mapsto \binom{13n}{3n}$), $u^3(1-u)^{10}$, `u0=1/12`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#15** | Same as `14C-1`. |
| `14C-6` | Full gen. Raney `(13, 4)` ($\binom{13m/4}{m}$, $m \ge 0$; $m=4n \mapsto \binom{13n}{4n}$), $u^4(1-u)^9$, `u0=1/10`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#16** | Same as `14C-1`. |
| `14C-7` | Full gen. Raney `(13, 5)` ($\binom{13m/5}{m}$, $m \ge 0$; $m=5n \mapsto \binom{13n}{5n}$), $u^5(1-u)^8$, `u0=1/10`, `p=3,4 (log,pure), p=5 (log)` | `proved` (`5` certs, `35/35` mut.) | **`L2-Confirmed`** *(corpus-qual.)* | **#17** | Same as `14C-1`. |
| *(Abel ×3)* | `9D-008` audit/`9D-011`, `9D-020` audit/`9D-023`, `9D-020` doc | `component_identity_proved` / `infinite_series_reduction_checked` (`30/30` mut.) | **`Known`** | **`0`** | 1-line Abel reductions to Apéry (1979), $\arcsin(1/2)^2$, and Euler $\ln(2)^2$. For `9D-020` doc, ONLY the L0 `PolyIdentity` component is proved (`Checked` / `Known`, not end-to-end `Proved`). |
| *(`14C-U1..U9`)* | Full gen. Raney `(5,2),(7,2),(7,3),(8,3),(9,4),(9,2),(10,3),(11,2),(11,3)` | `proved` (`41` certs, `287/287` mut.) | *Upgrade of `11C`/`12C`* | **`0`** | End-to-end full generalized-Raney infinite-series lifts (no residue-class projection verified) upgrading existing Stage 11C/12C polynomial cores. Strictly not double-counted. |
| *(`14A-OBS-1..2`)* | `Dougall (3,1,1,1)` (`+27/64`), `Dixon (4,1,1)` (`+256/729`) | `wz_only` ($N^{3/2}$ saddle rejection) | — | **`0`** | Soundly rejected at `d1(lambda_2 * N) < 0`. `0/4` OEIS hits. |
| *(`9D-019`, `9C-077`)* | Odd-2-adic `2/27` lead; `(0,1,1)` `C(3n,n)` lead | `numeric` (`6/6` PF L0 mut. on `9C-077`) | `L1-Only` | **`0`** | `9D-019`: exact 2-adic parity obstruction (`960` Dougall tuples scanned). `9C-077`: L0 partial fraction proved plus bounded `n=1`, `18`-sample `k`, deg `<= 8` pole scan (does NOT establish unrestricted rational-WZ uniqueness or exponential denominator growth). Both remain unproved `numeric`. |

---

## 7. Conservative Collapsed Method-Family Count (`9` Total)

Grouping all Stage 8–14 `L2-Confirmed` instances that share one algebraic construction ansatz gives **`9` conservative overarching method-families** (`5` unqualified + `4` corpus-qualified):

- **Unqualified (`5`, unchanged from Stage 12)**:
  1. `6C-1/4A`: Iterated quadratic Bauer–Muir PCFs for ${}_2F_1(1, 1; r+1/2; -1/(4p))$.
  2. `6C-2/4B-1`: Iterated quadratic Bauer–Muir PCFs for $q$-th root Lerch–`arctan` integrals.
  3. `6C-3/4B-4`: Iterated quadratic Bauer–Muir PCFs for $(1+1/p)^{-1/q}$ (low-impact).
  4. `12A-5`: Non-constant-Casoratian degree-`(10, 4)` cleared `MatrixGauge` for $s = 3$ alternating Hurwitz–Lerch series (`lc(b)^2/lc(a): 9 -> 49`).
  5. `12A-9 / 12A-10`: Even-multiplier `(2d+2)` parabolic Bauer–Muir ${}_3F_2(-1)$ towers (`16 -> 64 -> 144`).
- **Corpus-qualified (`4`, `+1` in Stage 14)**:
  6. `6A-2/6A-3 + 11B-1..5 + 12B-1..9`: Asymmetric Pochhammer bivariate WZ deformation with `TailMajorant::Geometric` (`15` families).
  7. `FC-MS + 11C-1..3`: Unit-ratio $Q = 1$ Fuss–Catalan polynomial Beta-differential core (`p in {3..7}`).
  8. `11C-4..9 + 12C-1..7 + 14C-1..7` *(plus `14C-U1..U9` upgrades)*: Non-unit $Q \in \{2..5\}$ generalized-Raney Beta-differential core and end-to-end full generalized-Raney infinite-series lifts (no residue-class projection verified; `0` new collapsed method-families from `14C-1..7`).
  9. **`14A-1..10` *(new collapsed method-family in Stage 14)***: Positive-step linear-saddle shift-deformed Dougall/Dixon WZ infinite-series family for positive Taylor orders `1..=4` (`3` primitive slope tuples: `Dougall (4,1,1,1)`, `Dougall (5,2,1,1)`, `Dixon (6,1,1)`).

*(Split-sensitivity disclosure: counting `12A-9`/`12A-10`, `12B-6..9`, and `14A` Dixon `(6,1,1)` separately yields `12` method-families.)*

---

## 8. Open Actions Before Any Public Priority Claim

1. Inspect full PDFs (via institutional library access, never bypassing gates) of **Chu & Zhang (2014)**, **Li & Chu (2025/2026)**, **Chu (2018)**, and **Wang, Li & Xu (2022)** (plus full generalized-Raney series literature) before removing corpus qualification on `14A-1..10`, `14C-1..7`, or prior Stage 8/11/12 families.
2. Update [CONSOLIDATED_L2_REGISTRY.md](file:///data/user/GenesisDiscovery/docs/CONSOLIDATED_L2_REGISTRY.md) and `PLAN.md` in Stage 14 acceptance to reflect the new cumulative count **`55` `L2-Confirmed` (`6` unqualified + `49` corpus-qualified)** and `14B-1`'s `Known-Equivalent` status.
3. Temporary downloaded arXiv `.tex` sources and Python audit scripts reside in session scratch only (not committed to the repository).
