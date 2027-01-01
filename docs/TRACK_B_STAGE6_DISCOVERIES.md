# Track B Stage 6 Discoveries: Unconditional 2D Deformed WZ Sums, Exact Fuss–Catalan Series Lifts, and Depth-3/Depth-4 Parametric PCFs

Audit date: `2027-01-01`.
Scope: Stage 6.2 Track B discovery and verification binary in [track_b_stage6.rs](../crates/discover/src/bin/track_b_stage6.rs).
Every proof certificate passes 100% pure-Rust verification in `crates/verify/` with zero C dependencies, zero `.unwrap()` or `.expect()` calls, zero `benchmarks/` references, and a worker cap of $\le 32$ threads.
All deduplication checks run against `TrackBRegistry` (`1,359` series records, `155` basis pivots, `429` canonical $p = 2$ lift laws, `32` reference PCF classes, and `800` indexed tail keys over shifts `12..=36`).

This report keeps verified facts, heuristic numerical measurements, obstructions, and literature status strictly separate.
Evidence levels (`proved`, `checked`, `numeric`, `unknown`) are never merged.
No novelty claim is made in this report; Section 5 records the conservative prior-art audit (`37` `search_web` queries, abstracts/metadata only).

---

## 1. Executive Summary

| Family | Pure-Rust Verifier | Verified Certificates | Negative Mutations Rejected | Evidence Level | Registry Deduplication | Runtime (ms, $\le 32$ threads) | Literature Status |
|---|---|---|---|---|---|---|---|
| **Family 6A — Unconditional 2D Deformed WZ Infinite-Sum Equalities** | [deform_series.rs](../crates/verify/src/deform_series.rs) (`verify_two_index_deformed_sum`) | **25** `TwoIndexDeformedSumCert` (`9` Stage 4 upgrades + `16` additional shift variations, all over $\mathbb{R}[s, t]/(s^5, t^4)$ with finite $\mathbb{Q}$ cert arithmetic) + **18** order-$t^3$ `DeformedHarmonicGoal` | **127 / 127** (`5` per cert + `2` global boundary traps; `0` accepted) | **`proved`** (unconditional 2D infinite-sum equality in $\mathbb{R}[s, t]/(s^5, t^4)$); **`numeric`** (`f64` partial-sum checks in §2.3) | Bivariate 2D deformed WZ sums outside single-harmonic V7 grammar; `6A-4` is the exact 2-step regrouping of `6A-1` | `40,666.1` | `known` (`6A-1` at $a_0=1$ and `6A-4`); `known method, exact-form priority unresolved` (shifts $a_0 \neq 1$, `6A-2`/`6A-3`, $t^3$ extractions; §5) |
| **Family 6B — Exact Higher-Power Fuss–Catalan Series Evaluations** | [fuss_catalan.rs](../crates/verify/src/fuss_catalan.rs) (`verify_exact_binomial_series_lift`) | **108** `ExactBinomialSeriesLiftCert` (`48` pure-rational $c_{\log} = 0$ + `60` single-logarithm $c_{\log} \neq 0$) across $p \in \{3, 4, 5, 6\}$ + **108** $10^{-20}$ exact interval checks | **540 / 540** (`5` per cert; `0` accepted) | **`proved`** (algebraic change of variables, antiderivative, and endpoint proof + exact $10^{-20}$ interval check) | Outside Stage 1 $p = 2$ lift catalog (`429` canonical laws) | `282,529.9` | `known method, exact-form priority unresolved` (classical Lambert substitution + rational integration; §5) |
| **Family 6C — Depth-3 & Depth-4 Iterated Parametric Bauer–Muir PCFs** | [parametric.rs](../crates/verify/src/pcf/parametric.rs) (`verify_parametric_pcf`) | **28** accelerated parametric PCFs: `16` ${}_2F_1$ (`r in 1..=4`, Depths `1..=4`, all $p \ge 2$) + `6` Depth-2 Lerch/algebraic ($p \ge 2$) + `6` Depth-3 shifted-domain ($p \ge p_{\min}^{(3)}$); `6` exact $p_{\min} = 2$ Depth-3 obstructions documented | **140 / 140** (`5` per survivor; `0` accepted) | **`proved`** (Euler-series equivalence over all real $p \ge p_{\min}$); **`numeric`** ($N = 20$ digit gains vs 81-summand Euler partial sums) | **106 / 106** exact-key `no_match_within_bounds` AND **106 / 106** label-agnostic structural tail scans with zero matches across all `32` reference classes (`800` tail keys) | `3,869.9` | `known method, exact-form priority unresolved` (Bauer–Muir + Gauss contiguous; Cohen `2607.06581` / `2409.06086` full PDF unchecked; §5) |

Total negative mutations tested across all three families: **807 / 807 rejected (0 accepted)**.
Total end-to-end release runtime: `328,883.0 ms` (`328.9 s`, dominated by exact `BigRational` $10^{-20}$ interval checks near the small-branch boundary $u_0 = 1/7$ at $p = 6$ where $\rho \approx 0.9868$).

---

## 2. Family 6A — Unconditional 2D Deformed WZ Infinite-Sum Equalities

### 2.1 Verification Scope and Diagonal-Boundary Closure

A *two-index deformed Wilf–Zeilberger (WZ) sum certificate* (`TwoIndexDeformedSumCert`) certifies the unconditional infinite-sum equality

$$\sum_{k \ge 0} F(0, k; s, t) = \sum_{n \ge 0} G(n, 0; s, t) \qquad \text{in } \mathbb{R}[s, t] / (s^{M+1}, t^{N+1}).$$

(Finite certificate arithmetic is executed in $\mathbb{Q}[s, t]/(s^{M+1}, t^{N+1})$; infinite sums of rational terms may have real irrational Taylor coefficients such as $\zeta(3)$ or $\log 2$.)

In Stage 4, `verify_deformed_wz` verified the algebraic telescoping relation and single-axis majorants, while diagonal-boundary vanishing remained an external analytic derivation.
In Stage 6, `verify::deform_series::verify_two_index_deformed_sum` closes both diagonal boundaries inside the pure-Rust trusted kernel on the declared closed polydisc $|s| \le r_s, |t| \le r_t$:

1. **Vertical boundary vanishing** ($\lim_{N \to \infty} \sum_{k \ge 0} |F(N, k; s, t)| = 0$): certified by a uniform geometric contraction `n_majorant` ($0 < r_N < 1$ on `TailAxis::N` for $n \ge n_0$) together with `k_majorant` (Raabe $\alpha > 1$ on `TailAxis::K`) and strict polydisc non-vanishing of `q_n`, `q_k`, and `cert_den`.
2. **Horizontal boundary vanishing** ($\lim_{K \to \infty} \sum_{n \ge 0} |G(n, K; s, t)| = 0$): the verifier computes the pure-$k$ degree $d_0$ of `cert_den_lo` at $n = 0$, the overall $k$-degree $d_{\text{all}}$ of `cert_den_lo` for $n \ge 1$, and the exact uniform $k$-growth exponent $d_G = \text{cert\_k\_growth}$ of $|G(n, k; s, t) / F(n, k; s, t)|$, and enforces the strict margin $\alpha - d_G > 0$.

**Ratio and regrouping notes:**
- *Limiting ratios vs certified upper bounds:* The asymptotic geometric contraction ratios along $n$ are $\rho_n = 1/4$ (`6A-1`), $\rho_n = 4/27$ (`6A-2`, `6A-3`), and $\rho_n = 1/16$ (`6A-4`). Because uniform coefficient-wise polynomial bounds absorb finite-index and polydisc perturbations, the certified uniform geometric upper bounds are $r_N = 1/2$ (`6A-1`), $r_N = 1/3$ (`6A-2`, `6A-3`), and $r_N = 1/8$ (`6A-4`), all starting at $n_0 = 2$.
- *Quartic regrouping:* Family `6A-4` is the exact two-step regrouping of Family `6A-1`: $F_4(n, k; s, t) = F_1(2n, k; s, t)$ and $G_4(n, k; s, t) = G_1(2n, k; s, t) + G_1(2n + 1, k; s, t)$. Its limiting ratio is $(1/4)^2 = 1/16$.

### 2.2 Complete Catalog of 25 Verified `TwoIndexDeformedSumCert` Certificates (`EvidenceLevel::Proved`)

All **25** certificates (`9` Stage 4 upgrades + `16` additional shift variations) are verified over the higher-order truncated ring $\mathbb{Q}[s, t]/(s^5, t^4)$ (`max_s = 4, max_t = 3`, extending Stage 4's $t^3$ modulus to $t^4$).
For the four $a_0 = 1$ instances, `verify_deformed_harmonic_goal` also verifies **18** order-$t^3$ harmonic extraction goals across $[s^0 t^3], [s^2 t^3], [s^4 t^3]$ (`TailAxis::K` on all four families, plus `TailAxis::N` on the two positive-term families `6A-3` and `6A-4`).

| ID | Family | Stage 4 Upgrade | Shift $a_0$ | Polydisc $(r_s, r_t)$ | Limiting $\rho_n$ | Certified $r_N$ ($n_0$) | Raabe $\alpha$ (`shift`) | $d_G$ (`cert_k_growth`) | $(d_0, d_{\text{all}})$ | Margin $\alpha - d_G$ | $t^3$ Goals | Mutations Rejected |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `6A1_koecher_a1` | `6A-1` Koecher–Apéry alt. | Yes | `1` | `(1/10, 1/10)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `3` | `5 / 5` |
| `6A1_koecher_a1_2` | `6A-1` Koecher–Apéry alt. | Yes | `1/2` | `(1/20, 1/20)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A1_koecher_a1_4` | `6A-1` Koecher–Apéry alt. | Yes | `1/4` | `(1/25, 1/25)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A1_koecher_a3_4` | `6A-1` Koecher–Apéry alt. | Yes | `3/4` | `(1/20, 1/20)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A1_koecher_a1_3` | `6A-1` Koecher–Apéry alt. | No | `1/3` | `(1/25, 1/25)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A1_koecher_a2_3` | `6A-1` Koecher–Apéry alt. | No | `2/3` | `(1/20, 1/20)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A1_koecher_a3_2` | `6A-1` Koecher–Apéry alt. | No | `3/2` | `(1/10, 1/10)` | `1/4` | `1/2` (`2`) | `2` (`4`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A1_koecher_a2` | `6A-1` Koecher–Apéry alt. | No | `2` | `(1/10, 1/10)` | `1/4` | `1/2` (`2`) | `2` (`5`) | `1` | `(1, 1)` | `1` | `0` | `5 / 5` |
| `6A2_cubic_alt_a1` | `6A-2` Asym. cubic alt. | Yes | `1` | `(1/20, 1/20)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(2, 2)` | `1/2` | `3` | `5 / 5` |
| `6A2_cubic_alt_a1_4` | `6A-2` Asym. cubic alt. | Yes | `1/4` | `(1/30, 1/30)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(2, 2)` | `1/2` | `0` | `5 / 5` |
| `6A2_cubic_alt_a3_4` | `6A-2` Asym. cubic alt. | Yes | `3/4` | `(1/25, 1/25)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(2, 2)` | `1/2` | `0` | `5 / 5` |
| `6A2_cubic_alt_a1_2` | `6A-2` Asym. cubic alt. | No | `1/2` | `(1/25, 1/25)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(2, 2)` | `1/2` | `0` | `5 / 5` |
| `6A2_cubic_alt_a1_3` | `6A-2` Asym. cubic alt. | No | `1/3` | `(1/30, 1/30)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(2, 2)` | `1/2` | `0` | `5 / 5` |
| `6A2_cubic_alt_a2_3` | `6A-2` Asym. cubic alt. | No | `2/3` | `(1/25, 1/25)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(2, 2)` | `1/2` | `0` | `5 / 5` |
| `6A2_cubic_alt_a2` | `6A-2` Asym. cubic alt. | No | `2` | `(1/20, 1/20)` | `4/27` | `1/3` (`2`) | `3/2` (`6`) | `1` | `(2, 2)` | `1/2` | `0` | `5 / 5` |
| `6A3_cubic_pos_a1` | `6A-3` Asym. cubic pos. | Yes | `1` | `(1/20, 1/20)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(3, 3)` | `1/2` | `6` | `5 / 5` |
| `6A3_cubic_pos_a1_2` | `6A-3` Asym. cubic pos. | No | `1/2` | `(1/25, 1/25)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(3, 3)` | `1/2` | `0` | `5 / 5` |
| `6A3_cubic_pos_a1_3` | `6A-3` Asym. cubic pos. | No | `1/3` | `(1/30, 1/30)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(3, 3)` | `1/2` | `0` | `5 / 5` |
| `6A3_cubic_pos_a2_3` | `6A-3` Asym. cubic pos. | No | `2/3` | `(1/25, 1/25)` | `4/27` | `1/3` (`2`) | `3/2` (`4`) | `1` | `(3, 3)` | `1/2` | `0` | `5 / 5` |
| `6A3_cubic_pos_a3_2` | `6A-3` Asym. cubic pos. | No | `3/2` | `(1/20, 1/20)` | `4/27` | `1/3` (`2`) | `3/2` (`5`) | `1` | `(3, 3)` | `1/2` | `0` | `5 / 5` |
| `6A4_quartic_pos_a1` | `6A-4` Quartic pos. (regrouping) | Yes | `1` | `(1/20, 1/20)` | `1/16` | `1/8` (`2`) | `2` (`4`) | `1` | `(5, 5)` | `1` | `6` | `5 / 5` |
| `6A4_quartic_pos_a1_2` | `6A-4` Quartic pos. (regrouping) | No | `1/2` | `(1/25, 1/25)` | `1/16` | `1/8` (`2`) | `2` (`4`) | `1` | `(5, 5)` | `1` | `0` | `5 / 5` |
| `6A4_quartic_pos_a1_3` | `6A-4` Quartic pos. (regrouping) | No | `1/3` | `(1/30, 1/30)` | `1/16` | `1/8` (`2`) | `2` (`4`) | `1` | `(5, 5)` | `1` | `0` | `5 / 5` |
| `6A4_quartic_pos_a2_3` | `6A-4` Quartic pos. (regrouping) | No | `2/3` | `(1/25, 1/25)` | `1/16` | `1/8` (`2`) | `2` (`4`) | `1` | `(5, 5)` | `1` | `0` | `5 / 5` |
| `6A4_quartic_pos_a2` | `6A-4` Quartic pos. (regrouping) | No | `2` | `(1/20, 1/20)` | `1/16` | `1/8` (`2`) | `2` (`6`) | `1` | `(5, 5)` | `1` | `0` | `5 / 5` |

**Negative mutations rejected (`127 / 127`, `0` accepted):**
Each of the 25 certificates passed 5 targeted negative mutation rejections:
1. Tighter geometric ratio $r_N$ below the limiting ratio $\rho_n$ (`1/8` for `6A-1`, `1/10` for `6A-2`/`6A-3`, `1/32` for `6A-4`).
2. Inflated Raabe exponent $\alpha$ above the asymptotic decay rate (`7/2` for `6A-1`/`6A-4`, `5/2` for `6A-2`/`6A-3`).
3. Corrupted `[s^1 t^1]` entry in `p_n`.
4. Swapped axis (`n_majorant` assigned `TailAxis::K`).
5. Polydisc coverage violation (`n_majorant` radius `s0 = r_s / 2 < r_s`).

Two global boundary soundness traps were also rejected: a sharp horizontal non-decay trap ($d_G = \alpha = 2$, margin `0`) and a non-vanishing vertical boundary trap ($\sum_k F(N, k) = (N + 2)/(N + 1) \to 1$).

### 2.3 Heuristic Numerical Cross-Checks (`EvidenceLevel::Numeric`)

The `f64` partial sums below are heuristic `numeric` cross-checks only; they are strictly separate from the `proved` certificates in §2.2.

| Source (Partial-Sum Terms) | Extracted Order | Analytic Target | Numeric Value (`f64`) | Heuristic Digits |
|---|---|---|---|---|
| `6A1_koecher_a1` ($N = 24$) | $[s^0 t^3]$ | $-10\,\zeta(6)$ | `-10.173430619844` | `15.76` |
| `6A1_koecher_a1` ($N = 24$) | $[s^2 t^3]$ | $-35\,\zeta(8)$ | `-35.142707466928` | `15.39` |
| `6A1_koecher_a1` ($N = 24$) | $[s^4 t^3]$ | $-84\,\zeta(10)$ | `-84.083544310737` | `15.47` |
| `6A4_quartic_pos_a1` ($N = 14$) | $[s^0 t^3]$ | $-10\,\zeta(6)$ | `-10.173430619844` | `16.00` |
| `6A4_quartic_pos_a1` ($N = 14$) | $[s^2 t^3]$ | $-35\,\zeta(8)$ | `-35.142707466928` | `15.39` |
| `6A4_quartic_pos_a1` ($N = 14$) | $[s^4 t^3]$ | $-84\,\zeta(10)$ | `-84.083544310737` | `16.00` |
| `6A1_koecher` ($a_0 = 1/3 - 2/3$, $N = 24$) | $[s^0 t^0]$ | $27\,L(3, \chi_{-3})$ | `23.868642917252` | `13.09` |
| `6A1_koecher` ($a_0 = 1/3 - 2/3$, $N = 24$) | $[s^0 t^1]$ | $-243\,L(4, \chi_{-3})$ | `-228.426240453141` | `14.09` |
| `6A1_koecher` ($a_0 = 1/3 - 2/3$, $N = 24$) | $[s^2 t^0]$ | $243\,L(5, \chi_{-3})$ | `235.574063184142` | `14.64` |
| `6A2_cubic_alt` ($a_0 = 1/3 - 2/3$, $N = 20$) | $[s^0 t^0]$ | $9\,L(2, \chi_{-3})$ | `7.031721716068` | `11.50` |

---

## 3. Family 6B — Exact Higher-Power Fuss–Catalan Series Evaluations (`EvidenceLevel::Proved`)

### 3.1 Exact Algebraic Lift Structure

For integer order $p \ge 2$ and power $j \ge 1$, let $B_p(z) = 1 + z B_p(z)^p$ be the Fuss–Catalan generating function on the small branch $z(u) = u(1 - u)^{p - 1}$ with $u \in (0, 1/p)$ and $B_p(z(u)) = (1 - u)^{-1}$.
Its power coefficients are the Raney–Fuss–Catalan integers $d_n(j) = \frac{j}{p n + j} \binom{p n + j}{n}$, so $B_p(z)^j = \sum_{n \ge 0} d_n(j) z^n$.

For any rational point $u_0 \in \mathbb{Q} \cap (0, 1/p)$ with $z_0 = u_0(1 - u_0)^{p - 1}$ and finite weighted shifts $\{(j_r, w_r)\}$, `verify::fuss_catalan::verify_exact_binomial_series_lift` proves in exact $\mathbb{Q}[u]$ and $\mathbb{Q}$ arithmetic (`EvidenceLevel::Proved`):

$$\sum_{n \ge 1} \frac{\sum_r w_r \, d_n(j_r)}{n} z_0^n = Q(u_0) - Q(0) + c_{\log} \ln(1 - u_0), \qquad Q(u) = \sum_{k=1}^{K} \frac{a_k}{(1 - u)^k},$$

where $K = \max_r j_r$, $c_{\log} = -p \sum_r w_r$, and for each $k \in \{1, \dots, K\}$:

$$a_k = \frac{1}{k} \left(\sum_{r:\, j_r > k} w_r - (p - 1) \sum_{r:\, j_r = k} w_r\right).$$

In particular, the logarithm cancels identically ($c_{\log} = 0$, giving an exact pure-rational series sum) if and only if $\sum_r w_r = 0$.

### 3.2 Verified Catalog Across $p \in \{3, 4, 5, 6\}$ (`108` Proved Certificates + `108` $10^{-20}$ Interval Checks)

We verified **12** exact rational small-branch points across $p \in \{3, 4, 5, 6\}$:

| Order $p$ | Rational $u_0$ | Exact $z_0 = u_0(1 - u_0)^{p - 1}$ | Exact Contraction Ratio $\rho = z_0 p^p / (p - 1)^{p - 1}$ | Pure-Rational Certs ($c_{\log} = 0$) | Single-Log Certs ($c_{\log} \neq 0$) |
|---|---|---|---|---|---|
| `3` | `1/4` | `9/64` | `243/256` | `4` | `5` |
| `3` | `1/5` | `16/125` | `108/125` | `4` | `5` |
| `3` | `1/6` | `25/216` | `25/32` | `4` | `5` |
| `4` | `1/5` | `64/625` | `16384/16875` | `4` | `5` |
| `4` | `1/6` | `125/1296` | `2000/2187` | `4` | `5` |
| `4` | `1/8` | `343/4096` | `343/432` | `4` | `5` |
| `5` | `1/6` | `625/7776` | `1953125/1990656` | `4` | `5` |
| `5` | `1/8` | `2401/32768` | `7503125/8388608` | `4` | `5` |
| `5` | `1/10` | `6561/100000` | `6561/8192` | `4` | `5` |
| `6` | `1/7` | `7776/117649` | `362797056/367653125` | `4` | `5` |
| `6` | `1/8` | `16807/262144` | `12252303/12800000` | `4` | `5` |
| `6` | `1/10` | `59049/1000000` | `43046721/48828125` | `4` | `5` |

At every $(p, u_0)$ point, **9** evaluations are proved (`interval_check_log10_tol: Some(20)` enabled on all `108` certs):
- **4 pure-rational combinations ($c_{\log} = 0$):** `(j=2, 1) + (j=1, -1)`, `(j=3, 1) + (j=1, -1)`, higher-power `(j=p+1, 1) + (j=1, -1)`, and 3-term second difference `(j=3, 1) + (j=2, -2) + (j=1, 1)`.
- **5 single-logarithm evaluations ($c_{\log} = -p$):** single-shift $j \in \{1, 2, 3, 4\}$ (`w = 1`) and multi-shift `(j=2, 2) + (j=1, -1)`.

#### Representative Verified Pure-Rational Evaluations ($c_{\log} = 0$, `EvidenceLevel::Proved`)

| $p$ | $u_0$ | $z_0$ | Weighted Shifts $\sum_r w_r d_n(j_r)$ | Exact Pole Vector $[a_1, \dots, a_K]$ | Exact Verified Value $\in \mathbb{Q}$ |
|---|---|---|---|---|---|
| `3` | `1/4` | `9/64` | $d_n(2) - d_n(1)$ | `[3, -1]` | `2/9` |
| `3` | `1/4` | `9/64` | $d_n(3) - d_n(1)$ | `[3, 1/2, -2/3]` | `77/162` |
| `3` | `1/4` | `9/64` | $d_n(4) - d_n(1)$ | `[3, 1/2, 1/3, -1/2]` | `62/81` |
| `3` | `1/4` | `9/64` | $d_n(3) - 2 d_n(2) + d_n(1)$ | `[-3, 5/2, -2/3]` | `5/162` |
| `4` | `1/5` | `64/625` | $d_n(2) - d_n(1)$ | `[4, -3/2]` | `5/32` |
| `4` | `1/5` | `64/625` | $d_n(3) - d_n(1)$ | `[4, 1/2, -1]` | `21/64` |
| `4` | `1/5` | `64/625` | $d_n(5) - d_n(1)$ | `[4, 1/2, 1/3, 1/4, -3/5]` | `5593/7680` |
| `4` | `1/5` | `64/625` | $d_n(3) - 2 d_n(2) + d_n(1)$ | `[-4, 7/2, -1]` | `1/64` |
| `5` | `1/6` | `625/7776` | $d_n(2) - d_n(1)$ | `[5, -2]` | `3/25` |
| `5` | `1/6` | `625/7776` | $d_n(3) - d_n(1)$ | `[5, 1/2, -4/3]` | `187/750` |
| `5` | `1/6` | `625/7776` | $d_n(6) - d_n(1)$ | `[5, 1/2, 1/3, 1/4, 1/5, -2/3]` | `132139/187500` |
| `5` | `1/6` | `625/7776` | $d_n(3) - 2 d_n(2) + d_n(1)$ | `[-5, 9/2, -4/3]` | `7/750` |
| `6` | `1/7` | `7776/117649` | $d_n(2) - d_n(1)$ | `[6, -5/2]` | `7/72` |
| `6` | `1/7` | `7776/117649` | $d_n(3) - d_n(1)$ | `[6, 1/2, -5/3]` | `65/324` |
| `6` | `1/7` | `7776/117649` | $d_n(7) - d_n(1)$ | `[6, 1/2, 1/3, 1/4, 1/5, 1/6, -5/7]` | `3372941/4898880` |
| `6` | `1/7` | `7776/117649` | $d_n(3) - 2 d_n(2) + d_n(1)$ | `[-6, 11/2, -5/3]` | `1/162` |

#### Representative Verified Single-Logarithm Evaluations ($c_{\log} = -p$, `EvidenceLevel::Proved`)

| $p$ | $u_0$ | $z_0$ | Shifts | Exact Pole Vector $[a_1, \dots, a_K]$ | Exact Verified Evaluation $Q(u_0) - Q(0) + c_{\log} \ln(1 - u_0)$ |
|---|---|---|---|---|---|
| `3` | `1/4` | `9/64` | $j = 1$ | `[-2]` | $-2/3 - 3 \ln(3/4)$ |
| `3` | `1/4` | `9/64` | $j = 2$ | `[1, -1]` | $-4/9 - 3 \ln(3/4)$ |
| `3` | `1/4` | `9/64` | $j = 3$ | `[1, 1/2, -2/3]` | $-31/162 - 3 \ln(3/4)$ |
| `3` | `1/4` | `9/64` | $j = 4$ | `[1, 1/2, 1/3, -1/2]` | $8/81 - 3 \ln(3/4)$ |
| `3` | `1/4` | `9/64` | $2 d_n(2) - d_n(1)$ | `[4, -2]` | $-2/9 - 3 \ln(3/4)$ |
| `4` | `1/5` | `64/625` | $j = 1$ | `[-3]` | $-3/4 - 4 \ln(4/5)$ |
| `4` | `1/5` | `64/625` | $j = 4$ | `[1, 1/2, 1/3, -3/4]` | $-713/3072 - 4 \ln(4/5)$ |
| `4` | `1/5` | `64/625` | $2 d_n(2) - d_n(1)$ | `[5, -3]` | $-7/16 - 4 \ln(4/5)$ |
| `5` | `1/6` | `625/7776` | $j = 1$ | `[-4]` | $-4/5 - 5 \ln(5/6)$ |
| `5` | `1/6` | `625/7776` | $j = 4$ | `[1, 1/2, 1/3, -1]` | $-1541/3750 - 5 \ln(5/6)$ |
| `5` | `1/6` | `625/7776` | $2 d_n(2) - d_n(1)$ | `[6, -4]` | $-14/25 - 5 \ln(5/6)$ |
| `6` | `1/7` | `7776/117649` | $j = 1$ | `[-5]` | $-5/6 - 6 \ln(6/7)$ |
| `6` | `1/7` | `7776/117649` | $j = 4$ | `[1, 1/2, 1/3, -5/4]` | $-301/576 - 6 \ln(6/7)$ |
| `6` | `1/7` | `7776/117649` | $2 d_n(2) - d_n(1)$ | `[7, -5]` | $-23/36 - 6 \ln(6/7)$ |

**Negative mutations rejected (`540 / 540`, `0` accepted):**
Every certificate rejected all 5 mutations: wrong `claimed_rational` (`+1/100`), wrong `claimed_log_coeff` (`+1`), wrong `z0` (`+1/1000`), branch-boundary violation `u0 = 1/p` (with consistent `z0`), and perturbed `pole_coeffs[0]` (`+1`).

---

## 4. Family 6C — Depth-3 & Depth-4 Iterated Parametric Bauer–Muir PCFs

### 4.1 Exact Equivalence-Scale Solver and Verification Boundary

A *finite-prefix equivalence scale* is a sequence of polynomials $c_k(p) \in \mathbb{Q}[p]$ (`prefix_scales`, non-vanishing for $p \ge p_{\min}$, defaulting to $1$ outside the prefix) that clears denominator polynomials $\phi_{k - 1}(p)$ during an iterated Bauer–Muir transform without altering the continued fraction's value.
Given a verified source `ParametricPcf` with overrides up to `max_src_ov` and a modifier $w(n, p)$, `track_b_stage6.rs` computes the exact generic tail $(a'(n, p), b'(n, p))$ by exact division in $\mathbb{Q}[n, p]$ and solves for the minimal positive-on-$[p_{\min}, \infty)$ polynomials $c_k(p) = \operatorname{lcm}_{\mathbb{Q}[p]}(D_{a,k}(p), D_{b,k}(p))$ via exact univariate GCD/LCM in $\mathbb{Q}[p]$.
Every resulting `ParametricPcf` and recursive `ParametricPcfCert::BauerMuir` chain is verified independently by `verify::pcf::parametric::verify_parametric_pcf`.

*Verification boundary:* `verify_parametric_pcf` proves exact equivalence to the underlying `EulerDirect` series and convergence over all real $p \ge p_{\min}$ (`EvidenceLevel::Proved`).
All `N = 20` decimal digit accuracies and gains compare exact `BigRational` convergents against 81-summand ($c_0 + 80$ terms) exact Euler partial sums at sampled integer values of $p$; those digit gains carry `EvidenceLevel::Numeric` only.

### 4.2 Full Depth-1 through Depth-4 Hierarchy for ${}_2F_1(1, 1; r + 1/2; -1/(4p))$ ($r \in \{1, 2, 3, 4\}$, All Real $p \ge 2$)

For $r \in \{1, 2, 3, 4\}$, the Depth-0 `EulerDirect` source uses $c_0 = 1$, $u(n, p) = -n^2$, and $v(n, p) = 2n(2n + 2r - 1)p$.
Iterating the quadratic modifiers $w_k(n) = n^2 - 2(k - 1)n$ ($k = 1, 2, 3, 4$) yields **16** `proved` parametric PCFs over all real $p \ge 2$ (`PositiveRatioBound` with $\varepsilon = 1/16$ and $n_0 \in \{2, 3\}$), all sharing the unified generic tail ($b_0 = 1$):

$$a^{(k)}(n, p) = 2 n p (n - 1)(n - k)(2n + 2r - 2k - 3), \qquad b^{(k)}(n, p) = (4p - 1) n^2 + \bigl((4r - 2)p + 2k\bigr) n.$$

All **8** Depth-3 ($w_3 = n^2 - 4n$) and Depth-4 ($w_4 = n^2 - 6n$) certificates are completely specified below (`*` marks an explicit finite-prefix override; generic tails start at $n = 5$ for Depth 3 and $n = 7$ for Depth 4; $b_0 = 1$ for every row):

#### Complete Depth-3 Initial Coefficients and `prefix_scales` ($p \ge 2$, $w_3 = n^2 - 4n$)

| $r$ | $a_1^*$ | $b_1^*$ | $a_2^*$ | $b_2^*$ | $a_3^*$ | $b_3^*$ | $a_4^*$ | $b_4$ (tail) | `prefix_scales` |
|---|---|---|---|---|---|---|---|---|---|
| `1` | `-1` | `6p - 3` | `84p - 12` | `20p - 4` | `360p^2` | `294p^2 + 3p` | `168p^2 - 24p` | `72p + 8` | `c_3 = 7p - 1` |
| `2` | `-1` | `10p - 3` | `124p - 12` | `28p - 4` | `2520p^2` | `1674p^2 + 27p` | `2232p^2 - 216p` | `88p + 8` | `c_3 = 31p - 3` |
| `3` | `-1` | `14p - 3` | `164p - 12` | `36p - 4` | `4536p^2` | `2706p^2 + 45p` | `4920p^2 - 360p` | `104p + 8` | `c_3 = 41p - 3` |
| `4` | `-1` | `18p - 3` | `204p - 12` | `44p - 4` | `2376p^2` | `1326p^2 + 21p` | `2856p^2 - 168p` | `120p + 8` | `c_3 = 17p - 1` |

#### Complete Depth-4 Initial Coefficients and `prefix_scales` ($p \ge 2$, $w_4 = n^2 - 6n$)

- **$r = 1$ (${}_2F_1(1, 1; 3/2; -1/(4p))$, `PositiveRatioBound { n0: 3, eps: 1/16 }`):**
  - `prefix_scales`: $c_3(p) = 23p - 9$, $c_4(p) = 113p^2 + p - 3$, $c_5(p) = 7p + 26$.
  - $b_0 = 1$, $a_1^* = -1$, $b_1^* = 6p - 8$, $a_2^* = 184p - 72$, $b_2^* = 20p - 12$,
  - $a_3^* = 28476p^3 - 3816p^2 - 792p + 108$, $b_3^* = 6762p^3 - 882p^2 - 219p + 36$,
  - $a_4^* = 57960p^5 + 192600p^4 - 84240p^3$, $b_4^* = 8136p^3 + 128p^2 - 8p$,
  - $a_5^* = 885920p^4 - 118720p^3 - 24640p^2 + 3360p$, $b_5^* = 770p^2 + 2860p + 420$,
  - $a_6^* = 2520p^2 + 9360p$, $b_6 = 156p + 12$ (tail).
- **$r = 2$ (${}_2F_1(1, 1; 5/2; -1/(4p))$, `PositiveRatioBound { n0: 3, eps: 1/16 }`):**
  - `prefix_scales`: $c_3(p) = 11p - 3$, $c_4(p) = 221p^2 + 3p - 1$, $c_5(p) = 31p + 8$.
  - $b_0 = 1$, $a_1^* = -1$, $b_1^* = 10p - 8$, $a_2^* = 264p - 72$, $b_2^* = 28p - 12$,
  - $a_3^* = 82212p^3 - 6840p^2 - 480p + 36$, $b_3^* = 18414p^3 - 1410p^2 - 135p + 12$,
  - $a_4^* = 859320p^5 - 12600p^4 - 60480p^3$, $b_4^* = 19448p^3 + 512p^2 - 24p$,
  - $a_5^* = 9865440p^4 - 820800p^3 - 57600p^2 + 4320p$, $b_5^* = 4030p^2 + 1040p + 180$,
  - $a_6^* = 18600p^2 + 4800p$, $b_6 = 180p + 12$ (tail).
- **$r = 3$ (${}_2F_1(1, 1; 7/2; -1/(4p))$, `PositiveRatioBound { n0: 3, eps: 1/16 }`):**
  - `prefix_scales`: $c_3(p) = 43p - 9$, $c_4(p) = 1091p^2 + 15p - 3$, $c_5(p) = 205p + 24$.
  - $b_0 = 1$, $a_1^* = -1$, $b_1^* = 14p - 8$, $a_2^* = 344p - 72$, $b_2^* = 36p - 12$,
  - $a_3^* = 536772p^3 - 31896p^2 - 2016p + 108$, $b_3^* = 116358p^3 - 6054p^2 - 567p + 36$,
  - $a_4^* = 39984840p^5 - 3687768p^4 - 979776p^3$, $b_4^* = 113464p^3 + 3200p^2 - 120p$,
  - $a_5^* = 393632800p^4 - 23390400p^3 - 1478400p^2 + 79200p$, $b_5^* = 30750p^2 + 3600p + 660$,
  - $a_6^* = 172200p^2 + 20160p$, $b_6 = 204p + 12$ (tail).
- **$r = 4$ (${}_2F_1(1, 1; 9/2; -1/(4p))$, `PositiveRatioBound { n0: 3, eps: 1/16 }`):**
  - `prefix_scales`: $c_3(p) = 53p - 9$, $c_4(p) = 541p^2 + 7p - 3$, $c_5(p) = 119p + 38$.
  - $b_0 = 1$, $a_1^* = -1$, $b_1^* = 18p - 8$, $a_2^* = 424p - 72$, $b_2^* = 44p - 12$,
  - $a_3^* = 331092p^3 - 15192p^2 - 2088p + 108$, $b_3^* = 70278p^3 - 2706p^2 - 561p + 36$,
  - $a_4^* = 14985432p^5 + 2240568p^4 - 812592p^3$, $b_4^* = 64920p^3 + 1792p^2 - 56p$,
  - $a_5^* = 133908320p^4 - 6144320p^3 - 844480p^2 + 43680p$, $b_5^* = 20230p^2 + 6460p + 780$,
  - $a_6^* = 128520p^2 + 41040p$, $b_6 = 228p + 12$ (tail).

#### Heuristic $N = 20$ Convergence Measurements for ${}_2F_1$ (`EvidenceLevel::Numeric`)

| Index $r$ | Depth-0 Euler ($p = 2 / 10$) | Depth-1 Gain ($p = 2 / 3 / 5 / 10$) | Depth-2 Gain ($p = 2 / 3 / 5 / 10$) | Depth-3 Gain ($p = 2 / 3 / 5 / 10$) | Depth-4 Gain ($p = 2 / 3 / 5 / 10$) | Depth-4 $N = 20$ Digits ($p = 2 / 10$) |
|---|---|---|---|---|---|---|
| `1` ($c = 3/2$) | `19.74 / 34.37` | `+3.03 / +3.00 / +2.97 / +2.96` | `+5.23 / +5.17 / +5.12 / +5.09` | `+6.98 / +6.90 / +6.83 / +6.77` | **`+8.40 / +8.29 / +8.21 / +8.14`** | `28.14 / 42.52` |
| `2` ($c = 5/2$) | `20.91 / 35.55` | `+2.57 / +2.54 / +2.52 / +2.50` | `+4.57 / +4.51 / +4.46 / +4.43` | `+6.19 / +6.11 / +6.04 / +5.99` | **`+7.52 / +7.42 / +7.34 / +7.27`** | `28.43 / 42.82` |
| `3` ($c = 7/2$) | `21.88 / 36.52` | `+2.36 / +2.34 / +2.31 / +2.29` | `+4.23 / +4.18 / +4.13 / +4.10` | `+5.76 / +5.69 / +5.62 / +5.57` | **`+7.03 / +6.93 / +6.85 / +6.79`** | `28.91 / 43.31` |
| `4` ($c = 9/2$) | `22.72 / 37.37` | `+2.23 / +2.21 / +2.18 / +2.17` | `+4.01 / +3.96 / +3.91 / +3.88` | `+5.47 / +5.40 / +5.34 / +5.29` | **`+6.68 / +6.59 / +6.51 / +6.45`** | `29.41 / 43.82` |

### 4.3 Depth-2 & Depth-3 Continuations on Lerch–$\arctan$ and Algebraic-Root Families

Both families admit exact quadratic Bauer–Muir modifier towers $w_k(n) = q n^2 - ((2k - 1)q - 1) n$ (and $w_k(n) = 3n^2 - (6k - 5)n$ for the cubic companion $2x$), because $\phi^{(k)}(n, p)$ reduces to a constant multiple of $n(n - 1)p$ at every depth:
- **Lerch–$\arctan$ ($q \in \{2, 3, 4\}$):** $a^{(k)}(n, p) = n p (n - 1)(q n - (k + 1)q + 1)^2$, $b^{(k)}(n, p) = q(p - 1) n^2 + (p + (2k + 1)q - 1) n$.
- **Cubic companion ($2 \int_0^1 \frac{x\,dx}{1 + x^3/p}$):** $a^{(k)}(n, p) = n p (n - 1)(3n - 3k - 1)^2$, $b^{(k)}(n, p) = 3(p - 1)n^2 + (2p + 6k + 1) n$.
- **Algebraic roots $(1 + 1/p)^{-1/q}$ ($q \in \{2, 3\}$):** $a^{(k)}(n, p) = q n p (n - 1)(n - k - 1)(q n - (k + 1)q + 1)$, $b^{(k)}(n, p) = q(p - 1) n^2 + ((2k + 1)q - 1) n$.

**Verified Depth-2 extensions over all real $p \ge 2$ (`6 / 6` verified, `EvidenceLevel::Proved`; $b_0 = 1$, generic tail starts at $n = 5$):**

| Family | $w_2(n)$ | $a_1^*, b_1^*$ | $a_2^*, b_2^*$ | $a_3^*, b_3^*$ | $a_4^*, b_4$ (tail) | `prefix_scales` | Conv. Cert | `numeric` $N = 20$ Gain ($p = 2 / 3 / 5 / 10$) |
|---|---|---|---|---|---|---|---|---|
| `6C2_lerch_q2_atan` | `2n^2 - 5n` | `-1`, `3p - 2` | `38p - 6`, `10p - 2` | `384p^2`, `399p^2 + 81p` | `2052p^2 - 324p`, `36p + 4` | `c_3 = 19p - 3` | `BM(2, 1/2)` | `+5.22 / +5.04 / +4.88 / +4.75` |
| `6C2_lerch_q3` | `3n^2 - 8n` | `-1`, `4p - 4` | `88p - 20`, `14p - 4` | `972p^2`, `660p^2 + 120p` | `4224p^2 - 960p`, `52p + 8` | `c_3 = 22p - 5` | `BM(2, 1/2)` | `+5.21 / +5.02 / +4.86 / +4.73` |
| `6C2_lerch_q4` | `4n^2 - 11n` | `-1`, `5p - 6` | `158p - 42`, `18p - 6` | `6144p^2`, `3081p^2 + 525p` | `23700p^2 - 6300p`, `68p + 12` | `c_3 = 79p - 21` | `BM(2, 1/4)` | `+5.20 / +5.02 / +4.86 / +4.72` |
| `6C2_lerch_q3_companion_2x` | `3n^2 - 7n` | `-2`, `5p - 2` | `82p - 8`, `16p - 2` | `1944p^2`, `1353p^2 + 300p` | `12300p^2 - 1200p`, `56p + 4` | `c_3 = 41p - 4` | `BM(2, 1/2)` | `+5.24 / +5.05 / +4.89 / +4.76` |
| `6C3_inv_sqrt` | `2n^2 - 5n` | `-1`, `2p - 2` | `28p - 6`, `8p - 2` | `144p^2`, `252p^2 + 54p` | `1008p^2 - 216p`, `32p + 4` | `c_3 = 14p - 3` | `BM(2, 1/2)` | `+5.64 / +5.45 / +5.29 / +5.15` |
| `6C3_inv_cbrt` | `3n^2 - 8n` | `-1`, `3p - 4` | `72p - 20`, `12p - 4` | `540p^2`, `486p^2 + 90p` | `2592p^2 - 720p`, `48p + 8` | `c_3 = 18p - 5` | `BM(2, 1/4)` | `+5.46 / +5.27 / +5.11 / +4.97` |

**Exact Depth-3 obstructions on $p \ge 2$ (`6 / 6` obstructed) and verified shifted-domain continuations ($p \ge p_{\min}^{(3)}$, `6 / 6` verified):**

On the full half-line $p \ge 2$, every one of the 6 Lerch and algebraic-root families hits an exact **prefix-positivity obstruction** at Depth 3: the accumulated shift makes $b_1(2) < 0$ (values `-3, -7, -11, -2, -5, -9`), violating the positive-prefix convergence requirement $b_1(p) \ge 0$ for all $p \ge p_{\min}$ in `PositiveRatioBound` and `BauerMuirContraction`.
Raising $p_{\min}$ to a shifted domain $p \ge p_{\min}^{(3)}$ where all required prefix positivity conditions and `prefix_scales` hold (excluding $a_1$, which stays $-1$ or $-2$) removes the obstruction, and all **6** Depth-3 certificates verify cleanly (`EvidenceLevel::Proved` on $p \ge p_{\min}^{(3)}$; $b_0 = 1$, generic tail starts at $n = 7$):

- **`6C2_lerch_q2_atan` ($w_3 = 2n^2 - 9n$):** obstructed at $p \ge 2$ ($b_1 = 3p - 9 < 0$ at $p = 2$). Verified on **$p \ge 5$** (`BauerMuirContraction { n0: 2, eps: 1/2 }`, `numeric` gain `+6.57 / +6.39 / +6.29` at $p = 5 / 10 / 20$):
  - `prefix_scales`: $c_3 = 6p - 5$, $c_4 = 243p^2 + 45p - 5$, $c_5 = p$.
  - $a_1^* = -1$, $b_1^* = 3p - 9$, $a_2^* = 108p - 90$, $b_2^* = 10p - 12$,
  - $a_3^* = 9234p^3 + 252p^2 - 460p + 30$, $b_3^* = 2394p^3 + 192p^2 - 144p + 10$,
  - $a_4^* = 262656p^5 - 218880p^4$, $b_4^* = 8748p^3 + 2760p^2 - 180p$,
  - $a_5^* = 174960p^4 + \frac{90720}{19}p^3 - \frac{165600}{19}p^2 + \frac{10800}{19}p$, $b_5^* = 55p^2 + \frac{60}{19}$,
  - $a_6^* = 750p^2$, $b_6 = 78p + 6$ (tail).
- **`6C2_lerch_q3` ($w_3 = 3n^2 - 14n$):** obstructed at $p \ge 2$ ($b_1 = 4p - 15 < 0$ at $p = 2$). Verified on **$p \ge 6$** (`BauerMuirContraction { n0: 2, eps: 1/4 }`, `numeric` gain `+6.49 / +6.36 / +6.26` at $p = 6 / 10 / 20$):
  - `prefix_scales`: $c_3 = 121p - 120$, $c_4 = 961p^2 + 160p - 20$, $c_5 = 352p - 15$.
  - $a_1^* = -1$, $b_1^* = 4p - 15$, $a_2^* = 242p - 240$, $b_2^* = 14p - 20$,
  - $a_3^* = 507408p^3 - 30840p^2 - 29760p + 2400$, $b_3^* = 79860p^3 - 1254p^2 - 5655p + 480$,
  - $a_4^* = 41399424p^5 - 42821460p^4 + 1749600p^3$, $b_4^* = 49972p^3 + 13952p^2 - 1280p$,
  - $a_5^* = 548000640p^4 - 33307200p^3 - 32140800p^2 + 2592000p$, $b_5^* = 28160p^2 - 1200p + 2025$,
  - $a_6^* = 517440p^2 - 22050p$, $b_6 = 114p + 12$ (tail).
- **`6C2_lerch_q4` ($w_3 = 4n^2 - 19n$):** obstructed at $p \ge 2$ ($b_1 = 5p - 21 < 0$ at $p = 2$). Verified on **$p \ge 7$** (`PositiveRatioBound { n0: 3, eps: 1/64 }`, `numeric` gain `+6.43 / +6.35 / +6.25` at $p = 7 / 10 / 20$):
  - `prefix_scales`: $c_3 = 214p - 231$, $c_4 = 12321p^2 + 1925p - 77$, $c_5 = 1975p - 406$.
  - $a_1^* = -1$, $b_1^* = 5p - 21$, $a_2^* = 428p - 462$, $b_2^* = 18p - 28$,
  - $a_3^* = 5840154p^3 - 639996p^2 - 279048p + 9702$, $b_3^* = 659334p^3 - 44916p^2 - 39144p + 1386$,
  - $a_4^* = 5193523200p^5 - 6673723392p^4 + 1152442368p^3$, $b_4^* = 837828p^3 + 217800p^2 - 23100p$,
  - $a_5^* = 70081848000p^4 - 7679952000p^3 - 3348576000p^2 + 116424000p$, $b_5^* = 207375p^2 - 42630p + 5040$,
  - $a_6^* = 4799250p^2 - 986580p$, $b_6 = 150p + 18$ (tail).
- **`6C2_lerch_q3_companion_2x` ($w_3 = 3n^2 - 13n$):** obstructed at $p \ge 2$ ($b_1 = 5p - 12 < 0$ at $p = 2$). Verified on **$p \ge 5$** (`BauerMuirContraction { n0: 2, eps: 1/2 }`, `numeric` gain `+6.60 / +6.41 / +6.31` at $p = 5 / 10 / 20$):
  - `prefix_scales`: $c_3 = 121p - 84$, $c_4 = 3481p^2 + 700p - 28$, $c_5 = 1025p - 44$.
  - $a_1^* = -2$, $b_1^* = 5p - 12$, $a_2^* = 242p - 168$, $b_2^* = 16p - 16$,
  - $a_3^* = 856326p^3 + 88656p^2 - 23688p + 672$, $b_3^* = 163713p^3 + 27078p^2 - 5652p + 168$,
  - $a_4^* = 482209200p^5 - 355456512p^4 + 14370048p^3$, $b_4^* = 194936p^3 + 67900p^2 - 2800p$,
  - $a_5^* = 5780200500p^4 + 598428000p^3 - 159894000p^2 + 4536000p$, $b_5^* = 87125p^2 - 3740p + 1620$,
  - $a_6^* = 1968000p^2 - 84480p$, $b_6 = 120p + 6$ (tail).
- **`6C3_inv_sqrt` ($w_3 = 2n^2 - 9n$):** obstructed at $p \ge 2$ ($b_1 = 2p - 9 < 0$ at $p = 2$). Verified on **$p \ge 7$** (`PositiveRatioBound { n0: 3, eps: 1/64 }`, `numeric` gain `+6.95 / +6.86 / +6.76` at $p = 7 / 10 / 20$):
  - `prefix_scales`: $c_3 = 14p - 15$, $c_4 = 148p^2 + 30p - 5$, $c_5 = 14p + 1$.
  - $a_1^* = -1$, $b_1^* = 2p - 9$, $a_2^* = 84p - 90$, $b_2^* = 8p - 12$,
  - $a_3^* = 12432p^3 - 144p^2 - 960p + 90$, $b_3^* = 3528p^3 + 84p^2 - 306p + 30$,
  - $a_4^* = 112896p^5 - 112896p^4 - 8640p^3$, $b_4^* = 4736p^3 + 1520p^2 - 120p$,
  - $a_5^* = 1243200p^4 - 14400p^3 - 96000p^2 + 9000p$, $b_5^* = 700p^2 + 50p + 75$,
  - $a_6^* = 8400p^2 + 600p$, $b_6 = 72p + 6$ (tail).
- **`6C3_inv_cbrt` ($w_3 = 3n^2 - 14n$):** obstructed at $p \ge 2$ ($b_1 = 3p - 15 < 0$ at $p = 2$). Verified on **$p \ge 8$** (`PositiveRatioBound { n0: 3, eps: 1/16 }`, `numeric` gain `+6.70 / +6.65 / +6.55` at $p = 8 / 10 / 20$):
  - `prefix_scales`: $c_3 = 17p - 20$, $c_4 = 693p^2 + 120p - 20$, $c_5 = p$.
  - $a_1^* = -1$, $b_1^* = 3p - 15$, $a_2^* = 204p - 240$, $b_2^* = 12p - 20$,
  - $a_3^* = 49896p^3 - 5220p^2 - 3840p + 400$, $b_3^* = 8262p^3 - 567p^2 - 735p + 80$,
  - $a_4^* = 1982880p^5 - 2332800p^4$, $b_4^* = 33264p^3 + 9216p^2 - 960p$,
  - $a_5^* = 997920p^4 - 104400p^3 - 76800p^2 + 8000p$, $b_5^* = 75p^2 + \frac{25}{3}$,
  - $a_6^* = 1260p^2$, $b_6 = 108p + 12$ (tail).

### 4.4 Dual Registry Deduplication and Negative Mutation Battery

To address the Stage 4 H3 finding (label-restricted exact-key lookup in `PcfTailKey`), every specialized PCF instance (`106` total: `16 * 4 = 64` for ${}_2F_1$, `6 * 4 = 24` for Depth-2 continuations, and `6 * 3 = 18` for Depth-3 shifted-domain continuations) was screened by **both** methods:

1. **Exact-key lookup (`TrackBRegistry::classify_pcf` at offset `24`, shift clearing `override_end`):** **106 / 106** returned `no_match_within_bounds` (zero `i64` Möbius overflows). Note that these exact-key calls assign placeholder constant labels (`ln2` for ${}_2F_1$, `pi` for Lerch integrals, `sqrt2`/`cbrt2` for algebraic roots), so the label-agnostic structural scan below is the primary bounded comparison.
2. **Label-agnostic structural tail ratio scan:** For every candidate specialization and every offset $j \in [12, 36]$, the exact 13-element scaling-invariant tail ratio vector $[a_{j+k}(p)/(b_{j+k}(p) b_{j+k-1}(p))]_{k=1}^{13}$ was compared in `BigRational` against all **800** indexed tail ratio vectors spanning all **32** reference PCF classes in `TrackBRegistry`, ignoring both `constant` label and Möbius matrix. Result: **106 / 106** returned zero structural tail matches. (As in Stage 1, this rules out shift/diagonal-scaling equivalence inside the bounded window `12..=36`; it does not rule out non-diagonal gauge maps or larger shifts.)

**Negative mutations rejected (`140 / 140`, `0` accepted):**
Each of the 28 verified accelerated PCFs rejected all 5 mutations: mutated finite-prefix override (`+1`), mutated `prefix_scales` (`+1` or injected vanishing scale `p - p_min`), mutated tail `a(n, p)` (`+1`), mutated tail `b(n, p)` (`+1`), and invalid convergence certificate (`BauerMuirContraction { n0: 2, eps: 0 }`).

---

## 5. Literature and Priority Audit (`Gemini Helium (High)` — Conservative Assessment)

Audit scope: `37` exact `search_web` queries executed on `2027-01-01` (abstracts/metadata only; full PDFs of cited papers and monographs were not inspected formula-by-formula).
**No novelty claim is made for Families 6A, 6B, or 6C.**

### 5.1 Verdict Summary

| Family / Sub-family | Conservative Verdict | Basis |
|---|---|---|
| **6A-1** ($a_0 = 1$, Koecher–Apéry alt., $\rho_n = 1/4$) | **`known`** | Koecher (1980) and Leshchiner (1981) generating function; WZ/Markov–WZ proofs by Pilehrood & Pilehrood (`arXiv:0801.3310`). |
| **6A-4** (quartic-symmetric pos., $\rho_n = 1/16$) | **`known`** | Exact 2-step regrouping of `6A-1` ($F_4(n,k)=F_1(2n,k)$, $G_4(n,k)=G_1(2n,k)+G_1(2n+1,k)$). |
| **6A-1** ($a_0 \neq 1$), **6A-2 / 6A-3** (asym. cubic, $\rho_n = 4/27$), and $t^3$ extractions ($\zeta(6,8,10)$, $L(k, \chi_{-3})$) | **`known method, exact-form priority unresolved`** | Hurwitz-zeta bivariate Markov–WZ identities exist in Pilehrood & Pilehrood (`arXiv:1104.3659`); WZ-seed/harmonic extraction exists in Au (`arXiv:2312.14051`, `arXiv:2602.08721`) and Hou & Sun (`arXiv:2604.15172`). |
| **6B** ($p \in \{3,4,5,6\}$, 108 rational/single-log Fuss–Catalan series evaluations) | **`known method, exact-form priority unresolved`** | Lambert's binomial power series $B_p(z)^j = (1-u)^{-j}$ at $z = u(1-u)^{p-1}$ is classical (Graham–Knuth–Patashnik, Ch. 5; Raney 1960; Młotkowski 2010); elementary rational integration yields $Q(u_0) - Q(0) - p\ln(1-u_0)$. |
| **6C** (Depth-3/4 ${}_2F_1(1,1;r+1/2;-1/(4p))$, Depth-2/3 Lerch–$\arctan$, cubic companion, $(1+1/p)^{-1/q}$) | **`known method, exact-form priority unresolved`** | Classical Bauer–Muir transforms and Gauss contiguous relations (DLMF §15.7) link $r \ge 2$ to $r = 1$ ($\operatorname{arsinh}$). Cohen (`arXiv:2409.06086`, 1,925 CFs; expanded to 676 pp. in `arXiv:2607.06581`), Chen & Liu (2025, `10.3390/math13152332`), and Stachowiak (`arXiv:2406.01295`) develop Bauer–Muir acceleration. |

### 5.2 Key Classical Reductions and Prior-Art References

- **Family 6A:** Koecher (1980), Leshchiner (1981), Almkvist & Granville (1999), Rivoal (2004), Bailey–Borwein–Bradley (2006), Pilehrood & Pilehrood (`arXiv:0801.3310`, `arXiv:1104.3659` — Hurwitz-zeta Markov–WZ), Chu & Zhang (2014), Au (`arXiv:2312.14051`, `arXiv:2602.08721`), Hou & Sun (`arXiv:2604.15172`). The Stage 6 contribution is kernel-certified 2D diagonal-boundary closure (`TwoIndexDeformedSumCert`).
- **Family 6B:** Lambert's binomial series (Graham–Knuth–Patashnik Ch. 5, Raney 1960, Młotkowski 2010), W. Chu (*Math. Commun.* 24(1), 83–90, 2019), Gould (*Combinatorial Identities*), Boyadzhiev, and Prodinger. Dividing by $n$ and substituting $t = u(1-u)^{p-1}$ turns every sum into an elementary partial-fraction integral; weight vectors with $\sum_r w_r = 0$ cancel the log term identically.
- **Family 6C:** DLMF §15.7 (Gauss CF), Lorentzen & Waadeland (1992), Cuyt et al. (2008), Bowman & Mc Laughlin (`arXiv:1812.08251`), Cohen (`arXiv:2409.06086`, `arXiv:2607.06581`), Chen & Liu (2025, `10.3390/math13152332`), Stachowiak (`arXiv:2406.01295`). Full database/dictionary PDFs were not searched coefficient-by-coefficient.

---

## 6. Reproducibility Commands

Run offline with thread cap $\le 32$:

```sh
export PATH="$HOME/.cargo/bin:$PATH" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 RAYON_NUM_THREADS=32
cargo fmt -p discover -- --check
cargo clippy --offline -p discover --bin track_b_stage6 -- -D warnings
cargo run --release --offline -p discover --bin track_b_stage6
```
