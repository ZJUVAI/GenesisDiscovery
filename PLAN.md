# GenesisDiscovery v2 Plan

Pure-Rust engine for **proving** and **discovering** mathematical equations and inequalities,
built on [`egglog`](https://github.com/egraphs-good/egglog) (3.0.0) and a minimal trusted verifier.

Archives: Python v1 constants engine on `legacy-python-2026-12` (`b68a60f`); pre-rewrite work on
`legacy-2026-11` (`b7f3128`).

---

## 1. Core Principles

- **Minimalist L0 Axioms**: `verify` trusts only 16 L0 atomic rules (ordered field arithmetic,
  $P^2 \ge 0$, polynomial ideal identity, strict denominator guards, `NonNegSquareDiff`, radical lifting,
  homogenization with weighted-degree & origin check, exact rational/interval counterexamples). No hardcoded Olympiad black boxes.
- **Strict `prover` / `verify` Separation (de Bruijn)**: `prover` searches freely (`egglog`,
  `clarabel` SDP, numerical search, future AI). `verify` is 100% pure Rust (zero C deps) and
  independently replays every certificate. **False proof red line = 0%.**
- **Leak-Free Discovery ↔ Proving Flywheel**:
  - **Discover**: generates reusable L1 lemmas (`library/l1_lemmas.jsonl`) purely from L0 axioms
    and general mathematical templates — **zero access to `benchmarks/`**. Every L1 lemma carries
    an L0 certificate verified by `verify`.
  - **Prove**: uses L0 rules, `egglog`, SOS, tangent-line decomposition, and discovered L1 lemmas
    to solve held-out competition benchmarks and save replayable certificates to
    `benchmarks/*_solution.jsonl.gz`.
- **Evidence Levels** (strictly mutually exclusive): `proved`, `disproved`, `numeric`, `known`,
  `checked`, `unknown`.

---

## 2. Layout

```text
crates/
  expr/      # Safe AST (no eval), parser, BigRational, rational intervals, sparse polynomials (DoS caps)
  egraph/    # Native egglog 3.0.0 bridge, demand-gated L0 rules, explicit step-table -> L0 DAG export
  verify/    # 100% pure-Rust minimal L0 DAG verifier & exact rational/interval counterexample checker
  prover/    # Baseline solver, Strategy trait (AI hook), tangent-line & pure-L0 SOS engines
  discover/  # Leak-free discovery: L1 lemmas, parametric bounds, evolutionary & cert-first synthesis
  bench/     # CLI: validate | discover | evo-discover | run (<= 48 threads) | replay
benchmarks/  # Suite 0–5 JSONL + replayable *_solution.jsonl.gz certificates (3,000 items total)
library/     # Leak-free L0-verified L1 lemmas (l1_lemmas.jsonl)
results/     # Scoreboards and traces (git-ignored)
```

---

## 3. Competition & Research Benchmark (3,000 Items, Partitioned by Source)

| Suite | File | Items | Source / Purpose |
| --- | --- | ---: | --- |
| **Suite 0** | `benchmarks/suite0_soundness.jsonl` | 200 | False inequalities/identities, near-true poly/rational & $0/0$ traps (**0% false proof red line**) |
| **Suite 1** | `benchmarks/suite1_algebraic.jsonl` | 200 | Competition polynomial, symmetric, conditional, composition & rational identities/equivalences |
| **Suite 2** | `benchmarks/suite2_ineqmath.jsonl` | 1,300 | **100% Pure IneqMath Corpus** (`train` + `dev` + `expanded`, `Bound`/`Relation`/`Prove`) |
| **Suite 3** | `benchmarks/suite3_constants.jsonl` | 300 | Pure-Rust Constants & PCF proofs: 60 soundness traps, 50 quadratics, 50 Euler series, 60 MatrixGauge, 40 shift gauges, 25 2×2 CMF, 15 3×3 CMF cocycles |
| **Suite 4** | `benchmarks/suite4_olympiad.jsonl` | 500 | **Olympiad Competition Corpus**: NeqLIPS (IMO/567/Evan Chen), miniF2F/v2, IMO-Steps, compfiles, IndiMathBench, FIMO, Formal-IMO & national/classic Olympiads |
| **Suite 5** | `benchmarks/suite5_research.jsonl` | 500 | **Research Papers Corpus**: Hilbert 17th non-SOS (Motzkin, Robinson, Choi–Lam, Stengle, Schmüdgen, Lax–Lax, Reznick), Shapiro ($n=3..23$), Harrison TPHOLs 2007, Hardy, Hilbert, Kantorovich/Pólya–Szegő/Grüss, HLP, Mitrinović, Cîrtoaje & matrix determinants |

Every solved item is saved to `benchmarks/<suite>_solution.jsonl.gz` and independently replayed with
`cargo run --release -p bench -- replay <file>`.

---

## 4. Discovery & Proving Iteration Log

All runs use `--release`, 32 threads (`OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1`), **0% false proofs**,
and **100% independent `bench replay`** verification.

| Round | Commit | What Changed (No Benchmark Leakage) | Total Proved | IneqMath (665) | Constrained (370) | Bound (173) | Relation (358) | P95 |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **v0.1 Baseline** | `0092e56` | Pure-L0 `clarabel` SDP + rational $LDL^T$ + positive-orthant weights + $(\sum x_i)^k$ | 267 (24.8%) | 91 (13.7%) | 9 | 18 | 50 | 1,460 ms |
| **v0.2** | `6329481` | Auto-homogenization (`S = K`), non-strict `HomogUnit`, radical conjugate multiplier, boundary witnesses, 512-bit $LDL^T$ guard | 320 (29.8%) | 137 (20.6%) | 57 | 27 | 77 | 365 ms |
| **Iter 1** | `967a869` | **Leak-free L1 discovery** (`bench discover`: **22 L0-verified lemmas** in `library/l1_lemmas.jsonl`) + automatic univariate tangent-line decomposition (`tangent.rs`) | 324 (30.1%) | 141 (21.2%) | 61 | 29 | 79 | 393 ms |
| **Iter 2** | `01c1289` | Strict `>` / `<` L0 margin proofs, cubic conjugate ($L^2+LR+R^2$) & $e_2$ multipliers, triple-product weights, multi-start `bound` optimizer | 326 (30.3%) | 142 (21.4%) | 68 | 30 | 81 | 366 ms |
| **Iter 3** | `dce570d` | **Exact Facial Reduction at $(1,\dots,1)$**, deg-2 homogenization (`a^2+b^2+c^2=K`), L1 radical upper-bound inline expansion, grammar L1 discovery (`22 → 104`) | 364 (33.9%) | 177 (26.6%) | 82 | 42 | 100 | 440 ms |
| **Iter 4** | `6d11337` | Product-based strict margins $\prod x_i (\sum x_i)^{d-n}$, deg-3 homogenization (`abc=K`), quadratic tangent bounds (`S - t^2 >= 0` & strict slack), general 1D scaling projection in `bound` | 368 (34.2%) | 181 (27.2%) | 85 | 44 | 102 | 933 ms |
| **Iter 5** | `bf85fa8` | Strict `RadicalNonNeg` ($A>0 \implies \sqrt{A}>0$), rational radicands $\sqrt{N/D}$, reciprocal-radical L1 inline expansion, `DiscoveryBudget` + canonical/subsumption pruning (`107` lemmas), 2-var Putinar lift | 370 (34.4%) | 182 (27.4%) | 85 | 44 | 103 | 994 ms |
| **Iter 6** | `40272a7` | **Exact Rational Linear Projection** (Peyrl-Parrilo RREF residual repair), `Ne*Ne -> Ne` product denominator guards, balanced `Poly::to_expr()` tree | 377 (35.1%) | 187 (28.1%) | 91 | 45 | 105 | 976 ms |
| **Iter 7** | `247eece` | Nested rational denominator guards (`Suite 1 = 150/150 = 100%`), unit-sphere homogenization $\sum x_i^2 = 1$ + Artin $\sum x_i^2$ multiplier | 378 (35.2%) | 187 (28.1%) | 91 | 45 | 105 | 1,102 ms |
| **Iter 8** | `bc983d0` | Pure-L0 algebraic substitutions (`subst.rs`): unit-product parametrization (`a_i = u_i/u_{i+1}`) + even-power halving (`x^2 -> u >= 0`) | 380 (35.3%) | 189 (28.4%) | 93 | 46 | 106 | 987 ms |
| **Iter 9** | `4232756` | Minimal `PowerRootLift` (`degree: k` in `RadicalLift`) for `^(1/3)`, `^(2/3)`, `^(3/2)`, `^(1/4)` + cube-root cubic conjugate multiplier | 382 (35.5%) | 191 (28.7%) | 95 | 46 | 107 | 1,210 ms |
| **Iter 10** | `237909e` | **Pure-L0 Titu / Cauchy-Schwarz Engel-form rational sum reduction** (`cauchy.rs`): collapses multi-denominator sums to 1 denominator (`Shapiro 4-var` 1/1, `olympiad` 1/1) | 408 (38.0%) | 215 (32.3%) | 100 | 53 | 118 | 1,217 ms |
| **Iter 11** | `dea5cbf` | Strict/weighted Titu (`Gt`/`Lt` + variable weights) + **pure-L0 radical Cauchy-Schwarz** ($\sum c_i \sqrt{A_i} \le R$, incl. irrational RHS $\sqrt{B}$) | 410 (38.1%) | 216 (32.5%) | 102 | 53 | 119 | 1,200 ms |
| **Iter 12** | `d0f37d7` | **Pure-L0 Complement Titu** ($\sum N_i/D_i \le R \iff \sum (D_i-N_i)/D_i \ge k - R$) for upper-bound rational sums (`ineqmath_dev` 12/44 = 27.3%) | 413 (38.4%) | 219 (32.9%) | 104 | 54 | 121 | 1,210 ms |
| **Iter 13** | `a874dcb` | **Minimal L0 `CaseSplitCert`** (`abs(E)` elimination + WLOG ordering splits) + **exact algebraic irrational `bound` constants** ($\sqrt{d}$, quadratic irrationals, cube roots) | 422 (39.3%) | 228 (34.3%) | 109 | 57 | 125 | 1,932 ms |
| **Iter 14** | `aa6bf0e` | **Pure-Rust Constants & PCF Engine (`verify::pcf`, `prover::pcf`)**: `ConstantQuadratic`, `EulerDirect`/`EulerViaGauge`, `MatrixGauge` (w/ `shift` & Bauer-Muir), `CmfCocycle`, auto `Numeric -> Proved` discovery upgrade (**Suite 3 = 50/50**) | 422 (39.3%) | 228 (34.3%) | 109 | 57 | 125 | 1,932 ms |
| **Iter 15** | `77efb48` | Generalized symmetric-point Facial Reduction `(c,...,c)` + per-block reduction + Titu/Cauchy `HomogUnit` & `RadicalLift` forwarding + canonical `bound` AST round-trip | 424 (39.4%) | 230 (34.6%) | 111 | 58 | 126 | 2,451 ms |
| **Iter 16** | `4f922f7` | Pure-L0 zero-cube-root Hölder lower bound & weighted Cauchy-Schwarz upper bound for $\sum P_i / \sqrt{D_i}$ (`holder.rs`, **IMO 2001 P2 proved!**) | 430 (40.0%) | 235 (35.3%) | 115 | 59 | 128 | 2,610 ms |
| **Iter 17** | `cf9b4f3` | Positive monomial GCD stripping + degree-12 3-var homogeneous SOS (`total_vars <= 1600`) | 439 (40.8%) | 244 (36.7%) | 122 | 61 | 132 | 3,180 ms |
| **Iter 18** | `08569b4` | 2nd-pass rational assumption seeding (`cert_builder.rs`) + Minimal-Square Engel + pure-L0 Reverse AM-GM (`cauchy.rs`) + `eq_mults` alignment fix | 458 (42.6%) | 262 (39.4%) | 133 | 68 | 140 | 3,920 ms |
| **Iter 19** | `844870c` | Exact `max_abs` target scaling + SOS-backed denom guards + pure-L0 `prod=1` reciprocal substitution (`subst.rs`, **IMO 2/2 = 100%!**) | 468 (43.5%) | 272 (40.9%) | 141 | 71 | 144 | 4,150 ms |
| **Iter 20–24** | `9123da0` | Dyadic Gram snapping + 2048-bit $LDL^T$ guard + minimal L0 `NonNegSquareDiff` rule + generalized weighted radical Cauchy-Schwarz + separable $e_2$ tangent + strict `bound` label verifier | 481 (44.7%) | 284 (42.7%) | 151 | 76 | 152 | 7,908 ms |
| **Iter 25–26** | `0c5f4e6` | Weighted-degree homogenization in `verify` + cyclic common-denom radical Cauchy + **Multi-Point Exact Rational Facial Reduction** + compound-ineq weights (**Motzkin non-SOS deg-6 proved!**) | 499 (46.4%) | 301 (45.3%) | 157 | 77 | 165 | 9,778 ms |
| **Iter 27–28** | `fdc4005` | Pure-L0 4-var `abcd=1` pairwise decomposition (`tangent.rs`) + denom power-sum AM-GM bounding (`cauchy.rs`) + cyclic telescoping tangent engine (`tangent.rs`) (**Suite 2 > 50%!**) | 511 (47.5%) | 313 (47.1%) | 161 | 79 | 171 | 7,580 ms |
| **Iter 29–30** | `b53f2f3` | **Suite 3 expanded to 300/300** (incl. 3×3 CMF cocycles) + `Interval::nth_root` ($k=2..6$) + assumption radicals + $k$-th root tangent & cube-root power-mean + **deterministic multi-step engine (`multistep.rs`)** + **parametric discovery harness (`novel_discover.rs`)** | 520 (48.4%) | 321 (48.3%) | 167 | 83 | 174 | 7,536 ms |
| **Iter 31–40** | `5a87a96` | Pure-L0 **Buffalo Way (`buffalo.rs`)**, general reciprocal & $\sqrt{x}$ variable substitutions (`multistep.rs`), square & 6th-power radical lifts (`holder.rs`), dynamic rational Facial Reduction (`sos.rs`), linear/mixed-denom radical bounds (`rad_lower.rs`) (**Suite 2 > 75%!**) | 689 (64.1%) | 490 (73.7%) | 258 | 124 | 265 | 4,411 ms |
| **Iter 41–45** | `95103f0` | Pure-L0 **Factorwise Weighted AM-GM (`amgm.rs`)** + `RadicalLift` degree cap `2..=8` + cubic `NonNegSquareDiff` ($k=3$) + 3-term radical AM-GM + `e_2` quadratic-radical factoring + `sos.rs` `base_nonneg` deg-4 fix + cyclic recip-pair SOS (**Suite 2 > 81%!**) | 729 (67.8%) | 530 (79.7%) | 282 | 132 | 285 | 4,411 ms |
| **Iter 46–49** | `13b59e3` | Pure-L0 $\sqrt{3}$ $e_2$/Schur/real-$s_3$ bounds, strict $\sqrt{a/(b+c)}$ & 2-var AM-GM, Carleman mixed-root SOS, sphere cubic Cauchy-Schwarz split, 4-var cubic-mean & cyclic cube-prod & cubic-denom, 5-var cyclic unit-prod Cauchy, Hölder $e_2 \ge 3$, `abc >= 1` cyclic/pow432/prod27_8, unit-sum deg-5 & $\sqrt{1/3+z^2}$, witness-safe `solve_bound` (**Suite 2 > 90%!**) | **793 (73.8%)** | **594 (89.3%)** | **331** | **153** | **315** | **3,457 ms** |
| **Bench v2** | *(this commit)* | **Source-partitioned 6-suite benchmark expansion (3,000 items total)**: Suite 0 (200), Suite 1 (200), Suite 2 pure IneqMath (1,300), Suite 3 Constants/PCF (300), Suite 4 Olympiad (500), Suite 5 Research Papers (500); zero-leakage blind baselines + 100% L0 replay | **2,290 / 3,000** | **1,047 / 1,300 (80.5%)** | **323 / 362** | **163 / 196** | **311 / 353** | **4,365 ms** |

### Current Suite Status (2,290 / 3,000 Verified Solutions, 100% Independent Replay, 0% False Proofs)
- **Suite 0 (Soundness, 200 items)**: **195 / 195** disprovable traps disproved (100%); 5 intentional $0/0$ undefined traps safely `Unknown`; **0 false proofs**; `bench replay` = **195/195 (100%)**.
- **Suite 1 (Algebraic, 200 items)**: **200 / 200 (100.0% proved!)** (`Equiv` 40/40, `Prove` 160/160); **0 false proofs**; `bench replay` = **200/200 (100%)**.
- **Suite 2 (IneqMath, 1,300 items)**: **1,047 / 1,300 (80.5% proved!)** (`Bound` 163/196, `Relation` 311/353, `Prove` 573/751; latency **P50 = 44 ms**, **P95 = 4,365 ms**); **0 false proofs**; `bench replay` = **1,047/1,047 (100%)**.
- **Suite 3 (Constants & PCF, 300 items)**: **300 / 300 (100.0% verified!)** — **240 / 240 proved** (`constant_quadratic` 50/50, `euler_series` 50/50, `matrix_gauge` 60/60, `shift_gauge` 40/40, `cmf_cocycle` 25/25, `cmf_cocycle3` 15/15) + **60 / 60 disproved** (`soundness_trap` 60/60), **0 false proofs**, **100% `bench pcf-replay`**, P50 = 3 ms, P95 = 205 ms.
- **Suite 4 (Olympiad, 500 items)**: **300 / 500 (60.0% verified!)** (298 proved + 2 disproved; NeqLIPS IMO 12/20, NeqLIPS 567 53+1/90, Evan Chen 26/39, miniF2F/v2 32/87, compfiles 19/36, IMO-Steps 14/67, IndiMath 7/13, FIMO 0/8, Formal-IMO 1/4, national Olympiads 11/12; latency **P50 = 24 ms**, **P95 = 7,562 ms**); **0 false proofs**; `bench replay` = **300/300 (100%)**.
- **Suite 5 (Research Papers, 500 items)**: **248 / 500 (49.6% proved!)** (252 `Unknown`: 248 `non_sos_or_high_degree`, 4 `radical_not_sos`; Hardy 11/13, Hilbert 8/10, Harrison 22/27, Shapiro 4/16 [$n=3..6$], bounded-domain Kantorovich/Pólya–Szegő/Grüss 0/46, Hölder/Radon 0/27, Aczél/Popoviciu hyperbolic 0/12, Stengle deg 6–42 0/10, matrix determinants 0/5; latency **P50 = 23 ms**, **P95 = 663 ms**); **0 false proofs**; `bench replay` = **248/248 (100%)**.
  - Leak-free `bench pcf-discover` (`library/discovered_pcfs.jsonl`): **31 `proved` + 0 `numeric`**.
  - Leak-free `bench novel-discover` (`library/parametric_candidates.jsonl`): **30 L0-proved** 3–5 variable weighted/sphere parametric sharp-constant candidates (`literature_checked: false`, ready for literature screening).

### Leak-Free L1 Discovery & Enumeration-Space Control (`library/l1_lemmas.jsonl`)
- **Explicit Budget (`DiscoveryBudget`)**: caps per-family grammar candidates (`120`) and total library size (`128`), with canonical pre-filtering (pruned **44 / 108 = 40.7%** of raw grammar candidates before numeric/L0 checks), numerical fast-reject (**8 / 108**), and subsumption/size pruning.
- **107 reusable L1 lemmas** discovered and L0-verified (zero benchmark access):
  - **13** general 2-var/3-var homogeneous/ratio bounds, **12** parametric univariate tangent & radical schemas (incl. $\sqrt{t} \le (t+1)/2$, $\sqrt{t} \ge 2t/(t+1)$, $1/\sqrt{t} \ge 2/(t+1)$), **56** grammar-enumerated univariate rational tangent bounds, **4** univariate radical tangent bounds, and **22** grammar-enumerated 3-var symmetric ratio bounds.

---

## 5. Next Breakthroughs (Phase 2 — Beyond Pure Deterministic SOS)

1. **Minimal L0 Extensions for Remaining Suite 2 Bottlenecks**:
   - Multi-point Facial Reduction (e.g. simultaneous `(1,1,1)` + boundary `(1,0,0)` / `(1,1,0)` for IMO 2001 P2 & Motzkin).
   - Multi-step / chained Cauchy-Schwarz, Hölder, and AM-GM reductions for remaining `radical_not_sos` & `bound_not_proved` items.
2. **AI-Guided `Strategy` (Solving the Enumeration-Space Ceiling)**:
   - Train/plug MCTS + neural/LLM policy into `prover::Strategy` using `benchmarks/*_solution.jsonl.gz` proof traces to select substitutions, Cauchy-Schwarz/AM-GM decompositions, and multipliers instead of blind grammar enumeration.
3. **Constants & RCF/PCF Engine (Suite 3 — Phase 2B Next)**:
   - Extend `verify::pcf` / `prover::pcf` to Conservative Matrix Fields (CMF), Creative Telescoping, and automatic symbolic proof upgrading of `Numeric` Ramanujan Machine discoveries into `Proved` certificates.
