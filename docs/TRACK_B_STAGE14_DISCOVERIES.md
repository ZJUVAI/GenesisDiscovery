# Stage 14.2: Track B Saddle-Boundary WZ, Stage 9 Lead Component Proofs, Full Generalized Raney Series Lifts, and Cross-Track Padé Export

**Date**: 2027-01-02
**Binaries**:
- [track_b_stage14.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/track_b_stage14.rs) -> [track_b_stage14.json](file:///data/user/GenesisDiscovery/results/stage14/track_b_stage14.json)
- [track_b_pade_export.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/track_b_pade_export.rs) -> [track_b_pade_lemmas.jsonl](file:///data/user/GenesisDiscovery/results/stage14/track_b_pade_lemmas.jsonl)
**Pure-Rust Kernel Verifiers Used (`0` C deps in `crates/verify`)**:
- [deform_series.rs](file:///data/user/GenesisDiscovery/crates/verify/src/deform_series.rs): `verify_saddle_shift_deformed_two_index_sum`, `verify_two_index_deformed_sum`
- [fuss_catalan.rs](file:///data/user/GenesisDiscovery/crates/verify/src/fuss_catalan.rs): `verify_exact_nonunit_binomial_series_lift`
- [checker.rs](file:///data/user/GenesisDiscovery/crates/verify/src/checker.rs) & [logic.rs](file:///data/user/GenesisDiscovery/crates/verify/src/logic.rs): `verify_proof`, `Certificate::check`
- [wz.rs](file:///data/user/GenesisDiscovery/crates/verify/src/wz.rs): `Proof::check`

---

## 1. Executive Summary (Measured Facts)

Stage 14.2 runs two leak-free pure-Rust discovery and export binaries (`0` references to `benchmarks/` in `crates/discover/`, `0` `.unwrap()`/`.expect()`/`panic!` calls in new code, at most `32` Rayon worker threads). Every `Proved` kernel certificate passes independent verification in `crates/verify` and `100%` negative-mutation rejection (`0` false acceptances). Where a Lane 14A constant label or a Lane 14B infinite-series reduction relies on an external classical analytic step (such as Hurwitz-zeta evaluation, a telescoping/Abel boundary limit, or Euler's `-2\ln(2)^2` series), that scope boundary is explicitly disclosed below.

### Task 14.2A (`track_b_stage14`)
- **Total new Stage 14.2 Track B families**: **`18`** *(Step 14.3 literature audit in [STAGE14_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE14_L2_AUDIT.md) confirmed **`17`** corpus-qualified `L2-Confirmed` families and downgraded `14B-1` to `Known-Equivalent` with `0` L2 credit)*
  - **Lane 14A** (Saddle-boundary WZ infinite-series families, positive orders `1..=4` ONLY): **`10`** `Proved` families spanning **`3`** primitive positive-step linear-saddle slope tuples (`Dougall (4, 1, 1, 1)`, asymmetric `Dougall (5, 2, 1, 1)`, and `Dixon (6, 1, 1)`), with **`80/80`** negative mutations rejected (`100%`). Plus **`2`** exact `E = 0` superlinear-$N^{3/2}$-saddle obstruction reports (`Dougall (3, 1, 1, 1)` and `Dixon (4, 1, 1)`, NOT counted in headline totals).
  - **Lane 14B** (Attack on Stage 9 `numeric` leads): **`1`** WZ component promotion (`14B-1`, `9D-008` Stage 9 doc Catalan series via alternating-`k` 2D WZ + L0 Gosper `PolyIdentity`; infinite-series telescoping limit and `4G` evaluation are external; later downgraded to `Known-Equivalent` in [STAGE14_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE14_L2_AUDIT.md)), **`3`** classical Abel-summation component reductions (`9D-008` audit/`9D-011` and `9D-020` audit/`9D-023` via L0 `PolyIdentity` + `verify::wz::Proof::check`; `9D-020` doc via L0 `PolyIdentity` ONLY — marked `Checked`/`Known` with `0` L2 novelty credit), and **`2`** remaining `EvidenceLevel::Numeric` leads (`9D-019` with exact 2-adic parity obstruction across `960` Dougall tuples, and `9C-077` with L0 partial fraction + bounded `n = 1` pole scan). Negative mutations rejected: **`48/48`** (`100%`, including `6/6` on `9C-077` partial-fraction L0).
  - **Lane 14C** (End-to-end `Proved` **full generalized Raney infinite-series** evaluations via `verify_exact_nonunit_binomial_series_lift`, summing over **all** `m >= 0` with mandatory exact dyadic interval check at `tol = 24` enforcing `<= 10^(-24)` width on both LHS and RHS; no residue-class projection to $\sum \binom{Pn}{Qn} z^n$ verified): **`7`** brand-new coprime `(P, Q)` families (`Q in {2, 3, 4, 5}`, `2*Q < P <= 13`, `35` end-to-end series certificates) plus **`9`** end-to-end full generalized-Raney infinite-series upgrades of Stage 11C/12C polynomial cores (`power in 3..=7`, `41` end-to-end series certificates, reported separately to prevent double counting). Total: **`76`** end-to-end certificates, **`532/532`** negative mutations rejected (`100%`).
- **Total negative mutations in `track_b_stage14`**: **`660 / 660` rejected (`100%`, `0` accepted)** (`115.846 s` wall time on `32` Rayon threads).

### Task 14.2B (`track_b_pade_export`)
- **Exported pure-L0 Padé & multiplicative-gauge archive**: **`425`** lemmas (`1-var = 137`, `2-var = 198`, `3-var = 90`, from `432` candidates) written to [track_b_pade_lemmas.jsonl](file:///data/user/GenesisDiscovery/results/stage14/track_b_pade_lemmas.jsonl) (`1,589,376` bytes, `0.60 s`).
- **Independent verification**: **`425 / 425` (`100%`)** pass both `verify::verify_proof` and `verify::logic::Certificate::check`.
- **Independent `LemmaBank::load_files` reload**: **`425 / 425` (`100%`)** entries reloaded (`local_orientations = 422`, `arity2_orientations = 198`).

---

## 2. Lane 14A — Saddle-Boundary WZ Infinite-Series Families

**Verifier**: `verify::deform_series::verify_saddle_shift_deformed_two_index_sum` (`EvidenceLevel::Proved`).
**Exact verified scope (verbatim)**: Every family `14A-1..10` proves the unconditional shift-deformed (`t = k + s`) 2D infinite-sum equality strictly for positive Taylor orders `1 <= a <= 4`:

$$[s^a] \sum_{k \ge 0} F(0, k + s) = [s^a] \sum_{n \ge 0} G(n, s) \qquad (a \in \{1, 2, 3, 4\})$$

Order `a = 0` is excluded because $S_{\infty}(0) = \lim_{N \to \infty} \sum_{k \ge 0} F(N, k) = 1 \neq 0$. Each certificate carries exact positive linear factorizations for `p_n0`, `q_n0`, `base_f_num`, and `base_f_den`, fixed-column vertical geometric contraction at $k = 0$, Raabe base-row $k$-majorant ($\alpha = 3/2$), exact saddle window $(\lambda_1, \lambda_2, \lambda_{\text{split}}, N_0, C_{\text{curv}})$, JSON round-trip replay, structural non-regrouping / bivariate-coprimality / non-telescoping checks, and `8/8` negative-mutation rejections.

**Verifier scope vs. external constant evaluation**: The Rust verifier proves the exact series identity $[s^a] \sum_{k \ge k_{\text{start}}} F(n_{\text{start}}, k + s) = [s^a] \sum_{n \ge n_{\text{start}}} G(n, k_{\text{start}} + s)$ for $1 \le a \le \text{max\_s}$ (`1..=4`). Symbolic identification of the LHS coefficients $[s^a] \sum_{k \ge 0} F(0, k + s)$ as named constants ($\pi^3, \pi^4, \pi^5, \pi^6, \zeta(3), \zeta(5), G, \beta(4), L(m, \chi_{-3})$) in the table below is an external classical Hurwitz-zeta evaluation (checked independently to 50 digits with `mpmath`, not checked by the Rust kernel).

**Slope-tuple disclosure**: The `10` verified families span **`3`** primitive positive-step linear-saddle slope tuples (`E = A - B - C - D >= 1` for Dougall, `A/2 - B - C >= 1` for Dixon): `Dougall (4, 1, 1, 1)` (`4` shifts), asymmetric `Dougall (5, 2, 1, 1)` (`3` shifts), and `Dixon (6, 1, 1)` (`3` shifts). Exact integer numerator and denominator arrays for `n = 0..5` of `[s^1] G(n, s)` and `[s^2] G(n, s)` are recorded in [track_b_stage14.json](file:///data/user/GenesisDiscovery/results/stage14/track_b_stage14.json) and audited in [STAGE14_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE14_L2_AUDIT.md).

| ID | Kernel & Initial Parameters | Rate | External Classical LHS Constants (`[s^1], [s^2], [s^3], [s^4]`) | Terms `(p_n, q_n, cnum, cden)` | First 2 Terms of `[s^1] G(n, s)` | Mut. Rej. |
| :--- | :--- | :---: | :--- | :---: | :--- | :---: |
| `14A-1` | `Dougall (4,1,1,1)` at `(1, 1/2, 1/2, 1/2)` | `+16384/19683` | Hurwitz $\zeta(m, 1/2)$ (`-7/2*zeta(3), pi^4/8, -31*zeta(5), pi^6/12`) | `(72, 77, 36, 44)` | `-8419/3375, -29408559104/41601569625` | `8/8` |
| `14A-2` | `Dougall (4,1,1,1)` at `(1, 3/4, 1/4, 1/2)` | `+16384/19683` | Catalan / $\beta$ (`-2*G, pi^3/4, -32*beta(4), 5*pi^5/12`) | `(90, 99, 52, 60)` | `-629/495, -37728256/158991525` | `8/8` |
| `14A-3` | `Dougall (4,1,1,1)` at `(1, 2/3, 1/3, 1/2)` | `+16384/19683` | Dirichlet $\chi_{-3}$ (`-3*L(2), 9*L(3), -27*L(4), 81*L(5)`) | `(90, 99, 52, 60)` | `-239/160, -611763/1724800` | `8/8` |
| `14A-4` | `Dougall (4,1,1,1)` at `(1, 5/6, 1/6, 1/2)` | `+16384/19683` | Mod-6 Dirichlet $\chi_{-3}$ (`-15/8*L(2), 81/8*L(3), -459/8*L(4), 2673/8*L(5)`) | `(81, 88, 44, 52)` | `-68879/60775, -108141084672/757017536275` | `8/8` |
| `14A-5` | `Dougall (5,2,1,1)` at `(1, 1/2, 1/2, 1/2)` | `+3125/4096` | Hurwitz $\zeta(m, 1/2)$ (`-7/2*zeta(3), pi^4/8, -31*zeta(5), pi^6/12`) | `(121, 130, 75, 85)` | `-478067/165375, -4451626385408/7030665266625` | `8/8` |
| `14A-6` | `Dougall (5,2,1,1)` at `(1, 3/4, 1/4, 1/2)` | `+3125/4096` | Catalan / $\beta$ (`-2*G, pi^3/4, -32*beta(4), 5*pi^5/12`) | `(110, 117, 65, 75)` | `-166393/121275, -8966561792/39399284925` | `8/8` |
| `14A-7` | `Dougall (5,2,1,1)` at `(1, 2/3, 1/3, 1/2)` | `+3125/4096` | Dirichlet $\chi_{-3}$ (`-3*L(2), 9*L(3), -27*L(4), 81*L(5)`) | `(132, 143, 85, 95)` | `-9301/5600, -2058213/6166160` | `8/8` |
| `14A-8` | `Dixon (6,1,1)` at `(1, 1/2, 1/2)` | `+7077888/9765625` | Hurwitz $\zeta(m, 1/2)$ (`-7/2*zeta(3), pi^4/8, -31*zeta(5), pi^6/12`) | `(90, 99, 63, 72)` | `-4564747/1488375, -429603780409950208/733502276601719625` | `8/8` |
| `14A-9` | `Dixon (6,1,1)` at `(1, 3/4, 1/4)` | `+7077888/9765625` | Catalan / $\beta$ (`-2*G, pi^3/4, -32*beta(4), 5*pi^5/12`) | `(90, 99, 63, 72)` | `-15118687/10392525, -16339772649766912/82648470976446375` | `8/8` |
| `14A-10` | `Dixon (6,1,1)` at `(1, 2/3, 1/3)` | `+7077888/9765625` | Dirichlet $\chi_{-3}$ (`-3*L(2), 9*L(3), -27*L(4), 81*L(5)`) | `(108, 121, 81, 90)` | `-9943/5600, -2107150443/7152745600` | `8/8` |

### 2.1 Honest `E = 0` Superlinear-Saddle Obstructions (NOT Counted in Headline)

Both `E = 0` boundary kernels pass the exact cleared WZ identity, denominator non-vanishing, base-row Raabe $k$-majorant, fixed-column vertical geometric contraction, exact positive linear factorizations, and $g_N'(\lambda_1 N) > 0$ inside `verify_saddle_shift_deformed_two_index_sum`, and are **soundly rejected** specifically at `d1(lambda_2 * N) < 0`:
- **`Dougall (3, 1, 1, 1)`** (`+27/64`, `(60, 60)` terms): $\lim_{N \to \infty} g_N'(u N) = \ln\frac{(u+3)(u+1)^3}{u(u+2)^3} > 0$ for all $u > 0$, so its saddle peak scales superlinearly as $t^*(N) = \Theta(N^{3/2})$.
- **`Dixon (4, 1, 1)`** (`+256/729`, `(49, 49)` terms): $\lim_{N \to \infty} g_N'(u N) = \ln\frac{(u+4)(u+1)^2}{u(u+3)^2} > 0$ for all $u > 0$, so its saddle peak also scales as $t^*(N) = \Theta(N^{3/2})$.
- Higher-degree linear-saddle kernels `Dougall (5, 1, 1, 1)` (`q_n0 = 175 > 160` terms) and `Dougall (6, 2, 2, 1)` (`deg_n = 19 > 18`) exceed the untouched verifier caps `MAX_POLY_TERMS = 160` and `MAX_NK_DEGREE = 18`.

---

## 3. Lane 14B — Attack on Stage 9 `numeric` Leads (`9D-008`, `9D-020`, `9C-077`, `9D-019`)

**Exact verifier scope disclosure**: In Lane 14B, `crates/verify` proves each listed **component identity** (`verify_two_index_deformed_sum`, `verify::wz::Proof::check`, and L0 `PolyIdentity`), NOT every analytic transformation or endpoint limit of the infinite-series labels (such as Gosper telescoping tail `H(M) -> 0`, Abel summation boundary limits `g(N+1)*H_N -> 0`, or classical constant evaluations `4G` and `-2\ln(2)^2`). In particular, `9D-020` (doc) only runs an L0 `PolyIdentity` check and is classified honestly as `component_identity_proved / infinite_series_reduction_checked` (`Checked` / `Known`), NOT `Proved`.

| Lead | Series Formula | Evidence / Scope | Verified Component Identities & External Steps / Obstructions | Novelty Accounting (Step 14.3) | Mut. Rej. |
| :--- | :--- | :---: | :--- | :--- | :---: |
| **`9D-008` (doc)** (`14B-1`) | $\sum_{m \ge 1} \frac{16^m (6m^3 - 11m^2 - 4m + 2)}{m^2 (2m+1) \binom{4m}{2m} \binom{2m}{m}} = -1 - 2G$ | **`Proved`** *(components)* / external tail limit & `4G` | `verify_two_index_deformed_sum` ($\mathbb{R}[t]/(t^5)$) on alternating-$k$ Catalan kernel $F_{\text{cat}}(n,k;t) = \frac{(-1)^k (n!)^2}{(k+1/2+t)_{2n+1}(k+1/2+t+n)}$ + `verify_proof` L0 `PolyIdentity` cleared Gosper polynomial identity for $9\text{D-008}(m) + \frac{1}{2} G_{\text{cat}}(m-1,0) = H(m) - H(m-1)$ with $H(m) = -\frac{2m-1}{2m+1} T(m)$. Tail limit $H(M) \to 0$ and $\sum F_{\text{cat}}(0,k;0) = 4G$ are external classical steps. | **`Known-Equivalent`** (`0` L2 credit in [STAGE14_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE14_L2_AUDIT.md): 1-line Gosper to Lupaș 2000 / `arXiv:2212.09965` Table 1) | `12/12` |
| **`9D-008` (audit / `9D-011`)** | $\sum_{n \ge 1} \frac{(-1)^n (25n^2 + 10n) H_n^{(2)}}{n^2 (2n+1) \binom{2n}{n}} = -4\zeta(3)$ | **`Checked`** *(components `Proved`)* | `verify_proof` L0 `PolyIdentity` proves the cleared Abel-ratio identity and `verify::wz::Proof::check` proves $\sum_{n \ge 1} \frac{(-1)^n}{n^3 \binom{2n}{n}} = -\frac{2}{5}\zeta(3)$; the infinite-series Abel boundary limit $g(N+1) H_N^{(2)} \to 0$ is checked externally. | **`Known`** (classical Apéry 1979 reduction; **`0`** L2 credit) | `12/12` |
| **`9D-020` (audit / `9D-023`)** | $\sum_{n \ge 1} \frac{(27n^2 + 18n) H_n}{n^2 (2n+1) \binom{2n}{n}} = \pi^2$ | **`Checked`** *(components `Proved`)* | `verify_proof` L0 `PolyIdentity` proves the cleared Abel-ratio identity and `verify::wz::Proof::check` proves $\sum_{n \ge 1} \frac{1}{n^2 \binom{2n}{n}} = \frac{\pi^2}{18}$; the infinite-series Abel boundary limit $g(N+1) H_N \to 0$ is checked externally. | **`Known`** (classical $\arcsin(1/2)^2$ reduction; **`0`** L2 credit) | `12/12` |
| **`9D-020` (doc)** | $\sum_{n \ge 1} \frac{(-1/2)^n (9n^2 + 4n) H_n}{n^2 (2n+1) \binom{2n}{n}} = -2\ln(2)^2$ | **`Checked`** *(L0 `PolyIdentity` component only)* | `component_identity_proved / infinite_series_reduction_checked`: `verify_proof` L0 `PolyIdentity` proves ONLY the cleared Abel-ratio polynomial identity; neither the Abel boundary limit nor the Euler evaluation $4 \sum_{n \ge 1} \frac{(-1/2)^n}{n^2 \binom{2n}{n}} = -2\ln(2)^2$ is verified by the Rust kernel. | **`Known`** (classical Euler reduction; **`0`** L2 credit) | `6/6` |
| **`9D-019`** | $\sum_{n \ge 1} \frac{8^n (20n - 6)}{n^3 \binom{2n}{n}^2 \binom{3n}{n}} = \pi^2$ | **`Numeric`** | **Exact 2-adic valuation parity obstruction**: Pochhammer rate $\rho = 2/27$ has odd $v_2(2/27) = +1$, whereas every integer-step unit-argument Gamma product has $v_2(\prod |m_i|^{\pm m_i}) = \sum \pm m_i v_2(|m_i|) \equiv 0 \pmod 2$ (`960` ordered Dougall tuples $(a; b \le c \le d)$ in $[-3..4]$ scanned, `0` hits). Requires non-unit $z = 2^{\pm 1}$ or half-integer transform. | Unchanged (`L1-Only`, NOT counted) | — |
| **`9C-077`** | $\sum_{n \ge 1} \frac{138n^2 - 102n + 21}{n^2 (2n-1)^2 \binom{3n}{n}} = 2\pi^2$ | **`Numeric`** | L0 `PolyIdentity` proves exact partial fraction $\frac{21}{n^2} + \frac{18}{(2n-1)^2} + \frac{18}{n(2n-1)}$ (`6/6` mutations rejected). A bounded pole scan over $0 \le a \le b \le 3$ fixing `n = 1`, sampling `18` values of `k` (`0..18`), and restricting numerator degree in `k` to `<= 8` over the fixed denominator ansatz finds only `(a=2, b=3)` (`6A-3`). This bounded scan does NOT establish unrestricted rational-WZ uniqueness, unrestricted non-existence, or exponential denominator growth. | Unchanged (`L1-Only`, NOT counted) | `6/6` (PF L0, included in `48/48`) |

---

## 4. Lane 14C — End-to-End `Proved` Full Generalized Raney Series Evaluations

**Verifier**: `verify::fuss_catalan::verify_exact_nonunit_binomial_series_lift` (`EvidenceLevel::Proved`, mandatory exact dyadic interval verification at `10^(-24)` enforcing `<= 10^(-24)` width on **both** LHS and RHS intervals before overlap, JSON round-trip replay, `7/7` negative mutations rejected per certificate).
**Exact series scope (verbatim)**: Every Lane 14C certificate proves the **full generalized Raney infinite series** summing over **all** integers $m \ge 0$:

$$\sum_{m \ge 0} \binom{P m / Q}{m} \sum_i w_i \frac{w_0^{m + Q d_i}}{(m + Q d_i)^{\text{power}}} = \text{claimed\_rational} + \text{claimed\_log\_coeff} \cdot \ln(1 - u_0)$$

where $w_0 = z_0^{1/Q} = u_0 (1 - u_0)^{(P - Q)/Q}$ and $z_0 = u_0^Q (1 - u_0)^{P - Q}$. Only the residue class $m = Q n$ equals the integer binomial term $\binom{Pn}{Qn} z_0^n$; this verifier does **not** project onto or prove the integer-indexed residue-class subseries $\sum_{n \ge 0} \binom{Pn}{Qn} z_0^n / \cdots$.
**Strict non-double-counting policy**: All `16` pairs satisfy `gcd(P, Q) == 1` and `2*Q < P` (zero `Q <-> P - Q` symmetry duplicates). Only the **`7`** coprime `(P, Q)` pairs never covered in Stages 11C or 12C are counted as new Stage 14 `(P, Q)` families; the **`9`** prior-stage pairs are reported separately as end-to-end full generalized-Raney infinite-series upgrades of Stage 11C/12C polynomial cores.

### 4.1 Seven Brand-New Coprime `(P, Q)` Full Generalized Raney Families (`14C-1..7`, `35` End-to-End Certificates)

| ID | Full Gen. Raney `(P, Q)` & Curve $z(u)$ | Branch Point $u_0$ | Contraction $\rho$ | First 5 Residue Terms $\binom{Pn}{Qn}$ ($m=Qn$) | Verified Orders (`1-log` + `pure-rat`) | Sample $p=3$ `1-log` $C_3$ | Certs / Mut. |
| :--- | :--- | :---: | :---: | :--- | :--- | :--- | :---: |
| `14C-1` | $\binom{11m/4}{m}$ ($m \ge 0$), $u^4(1-u)^7$ | `1/8` | `0.129745` | `1, 330, 319770, 354817320, 416714805914` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `6951097/49662412800` | `5` / `35/35` |
| `14C-2` | $\binom{11m/5}{m}$ ($m \ge 0$), $u^5(1-u)^6$ | `1/8` | `0.026802` | `1, 462, 646646, 1037158320, 1761039350070` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `62189069/407386980000` | `5` / `35/35` |
| `14C-3` | $\binom{12m/5}{m}$ ($m \ge 0$), $u^5(1-u)^7$ | `1/8` | `0.041519` | `1, 792, 1961256, 5567902560, 16735679449896` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `14843534/153376348125` | `5` / `35/35` |
| `14C-4` | $\binom{13m/2}{m}$ ($m \ge 0$), $u^2(1-u)^{11}$ | `1/16` | `0.509716` | `1, 78, 14950, 3262623, 752538150` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `1882306813/107084577600` | `5` / `35/35` |
| `14C-5` | $\binom{13m/3}{m}$ ($m \ge 0$), $u^3(1-u)^{10}$ | `1/12` | `0.271938` | `1, 286, 230230, 211915132, 206379406870` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `346745647/757240941600` | `5` / `35/35` |
| `14C-6` | $\binom{13m/4}{m}$ ($m \ge 0$), $u^4(1-u)^9$ | `1/10` | `0.118311` | `1, 715, 1562275, 3910797436, 10363194502115` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `511780453/6731030592000` | `5` / `35/35` |
| `14C-7` | $\binom{13m/5}{m}$ ($m \ge 0$), $u^5(1-u)^8$ | `1/10` | `0.024868` | `1, 1287, 5311735, 25140840660, 125994627894135` | `p=3 (log, pure), p=4 (log, pure), p=5 (log)` | `7105916047/36810323550000` | `5` / `35/35` |

### 4.2 Nine End-to-End Full Generalized Raney Upgrades of Stage 11C/12C Polynomial Cores (`14C-U1..U9`, `41` End-to-End Certificates — NOT Double-Counted)

| ID | Full Gen. Raney `(P, Q)` ($m \ge 0$) | Upgrades Prior Core | Verified Orders (`power in 3..=7`) | Certs / Mut. |
| :--- | :---: | :---: | :--- | :---: |
| `14C-U1` | $\binom{5m/2}{m}$ | `11C-4` | `p=3 (log, pure), p=4, p=5, p=6, p=7 (log)` | `6` / `42/42` |
| `14C-U2` | $\binom{7m/2}{m}$ | `11C-5` | `p=3 (log, pure), p=4, p=5, p=6 (log)` | `5` / `35/35` |
| `14C-U3` | $\binom{7m/3}{m}$ | `11C-6` | `p=3 (log, pure), p=4, p=5, p=6 (log)` | `5` / `35/35` |
| `14C-U4` | $\binom{8m/3}{m}$ | `11C-7 / 12C-3` | `p=3 (log, pure), p=4, p=5, p=6 (log)` | `5` / `35/35` |
| `14C-U5` | $\binom{9m/4}{m}$ | `11C-8` | `p=3 (log, pure), p=4, p=5 (log)` | `4` / `28/28` |
| `14C-U6` | $\binom{9m/2}{m}$ | `12C-4` | `p=3 (log, pure), p=4, p=5 (log)` | `4` / `28/28` |
| `14C-U7` | $\binom{10m/3}{m}$ | `12C-5` | `p=3 (log, pure), p=4, p=5 (log)` | `4` / `28/28` |
| `14C-U8` | $\binom{11m/2}{m}$ | `12C-6` | `p=3 (log, pure), p=4, p=5 (log)` | `4` / `28/28` |
| `14C-U9` | $\binom{11m/3}{m}$ | `12C-7` | `p=3 (log, pure), p=4, p=5 (log)` | `4` / `28/28` |

---

## 5. Task 14.2B — Cross-Track PCF -> Pure-L0 Padé Rational Envelope Archive

[track_b_pade_export.rs](file:///data/user/GenesisDiscovery/crates/discover/src/bin/track_b_pade_export.rs) derives rational upper and lower bounds directly from the continued-fraction polynomial splitting $P(s) = (s - 1)^a (s - m)^{2b} = \pm (A(s^2) - s B(s^2))$ for $s = \sqrt{1 + z}$ (giving exact factored pure-L0 squared gaps $k^a Y^a (k Y - (m^2 - 1) x^2)^{2b} \ge 0$ with zero SDP) and from exact Hermite-Padé matching of multiplicative-gauge rational functions.

| Exported Family | Arity | Mathematical Class | Count | Pure-L0 + `Certificate::check` | `LemmaBank` Reload |
| :--- | :---: | :--- | :---: | :---: | :---: |
| `pade_2var_sq_center` | `2` | `[1/1]`, `[2/1]`, `[2/2]` two-point Padé for $\sqrt{x^2 + (m^2-1)y^2}$ and $x/\sqrt{x^2 + (m^2-1)y^2}$ ($m \in 2..=12$, exact at both $x=y$ and $y=0$) | `66` | `66/66` (`100%`) | `66/66` |
| `pade_2var_nonsq_cf` | `2` | 1-point & two-point CF-convergent Padé for non-square $k \in \{1,2,4,5,6,7,9,10,11,12\}$ | `132` | `132/132` (`100%`) | `132/132` |
| `pade_3var_two_point` | `3` | `[1/1]`, `[2/1]`, `[2/2]` two-point Padé for $\sqrt{x^2 + (m^2-1)yz}$ and $x/\sqrt{x^2 + (m^2-1)yz}$ ($m \in 2..=12$, exact at both $x=y=z$ and $yz=0$) | `66` | `66/66` (`100%`) | `66/66` |
| `pade_3var_nonsq_cf` | `3` | Two-point CF-convergent Padé for 3-var non-square $k \in \{1,2,4,5,6,7\}$ | `24` | `24/24` (`100%`) | `24/24` |
| `mult_gauge_rat_envelope` | `1` | Rational envelopes $\frac{\alpha + \beta x^m}{1 + \gamma x^m}$ ($m \in \{1,2,3\}$) for $\frac{1}{(1+x^a)(1+x^b)}$ and $\frac{x^c}{1+x^a+x^b}$ | `137` | `137/137` (`100%`) | `137/137` |
| **Total** | `1–3` | [track_b_pade_lemmas.jsonl](file:///data/user/GenesisDiscovery/results/stage14/track_b_pade_lemmas.jsonl) (`1,589,376` bytes, `0.60 s`) | **`425`** | **`425/425` (`100%`)** | **`425/425` (`100%`)** |

---

## 6. Literature Audit Status & Future Proposals (Separated from Facts)

- **Completed Step 14.3 literature & OEIS audit**: Full-text arXiv `.tex` audits (`30` e-prints, `51` `.tex` files) and `78` live OEIS JSON API queries are completed and archived in [STAGE14_L2_AUDIT.md](file:///data/user/GenesisDiscovery/docs/STAGE14_L2_AUDIT.md). Summary: `17` new corpus-qualified `L2-Confirmed` families (`10` Lane 14A + `7` Lane 14C full generalized-Raney lifts), `14B-1` downgraded to `Known-Equivalent` (`0` L2 credit), and all paywalled/challenge-gated journal disclosures recorded.
- **Proposal (future verifier extensions)**:
  1. Adding a superlinear $t^*(N) = \Theta(N^{3/2})$ saddle-window verifier in `crates/verify/src/deform_series.rs` would extend `verify_saddle_shift_deformed_two_index_sum` to the $E = 0$ kernels `Dougall (3, 1, 1, 1)` (`+27/64`) and `Dixon (4, 1, 1)` (`+256/729`).
  2. Supporting non-unit argument $z = 2^{\pm 1}$ or half-integer quadratic/cubic hypergeometric transforms in `crates/verify/` is necessary to attack the odd-2-adic obstruction of `9D-019` (`2/27`).
