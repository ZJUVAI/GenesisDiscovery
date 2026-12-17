# GenesisDiscovery v2 Plan

Pure-Rust engine for **proving** and **discovering** mathematical equations and inequalities,
built on [`egglog`](https://github.com/egraphs-good/egglog) (3.0.0) and a minimal trusted verifier.

Archives: Python v1 constants engine on `legacy-python-2026-12` (`b68a60f`); pre-rewrite work on
`legacy-2026-11` (`b7f3128`).

---

## 1. Core Principles

- **Minimalist L0 Axioms**: `verify` trusts only 15 L0 atomic rules (ordered field arithmetic,
  $P^2 \ge 0$, polynomial ideal identity, strict denominator guards, radical lifting, homogenization
  with origin check, exact rational/interval counterexamples). No hardcoded Olympiad black boxes.
- **Strict `prover` / `verify` Separation (de Bruijn)**: `prover` searches freely (`egglog`,
  `clarabel` SDP, numerical search, future AI). `verify` is 100% pure Rust (zero C deps) and
  independently replays every certificate. **False proof red line = 0%.**
- **Leak-Free Discovery ↔ Proving Flywheel**:
  - **Discover**: generates reusable L1 lemmas (`library/l1_lemmas.jsonl`) purely from L0 axioms
    and general mathematical templates — **zero access to `benchmarks/`**. Every L1 lemma carries
    an L0 certificate verified by `verify`.
  - **Prove**: uses L0 rules, `egglog`, SOS, tangent-line decomposition, and discovered L1 lemmas
    to solve held-out competition benchmarks and save replayable certificates to
    `benchmarks/*_solution.jsonl`.
- **Evidence Levels** (strictly mutually exclusive): `proved`, `disproved`, `numeric`, `known`,
  `checked`, `unknown`.

---

## 2. Layout

```text
crates/
  expr/      # Safe AST (no eval), parser, BigRational, rational intervals, sparse polynomials (DoS caps)
  egraph/    # Native egglog 3.0.0 bridge, demand-gated L0 rules, explicit step-table -> L0 DAG export
  verify/    # 100% pure-Rust minimal L0 DAG verifier & exact rational/interval counterexample checker
  prover/    # Baseline solver, Strategy trait (AI hook), L1 discovery, tangent-line & pure-L0 SOS engines
  bench/     # CLI: validate | discover | run (<= 48 threads) | replay
benchmarks/  # Suite 0/1/2 JSONL + replayable *_solution.jsonl certificates (1,075 items total)
library/     # Leak-free L0-verified L1 lemmas (l1_lemmas.jsonl)
results/     # Scoreboards and traces (git-ignored)
```

---

## 3. Competition Benchmark (1,075 Items, Ordered Easy → Hard)

| Suite | File | Items | Purpose |
| --- | --- | ---: | --- |
| **Suite 0** | `benchmarks/suite0_soundness.jsonl` | 210 | False inequalities/identities, $0/0$ & origin traps (**0% false proof red line**) |
| **Suite 1** | `benchmarks/suite1_algebraic.jsonl` | 150 | Competition polynomial, symmetric, conditional & rational identities/equivalences |
| **Suite 2** | `benchmarks/suite2_inequalities.jsonl` | 715 | 50 classic Olympiad seeds + **665 dual-gated IneqMath** (`dev` 44 + `train` 621) |
| **Suite 3** | *(Phase 2)* | — | Constants & RCF/PCF discovery/proofs |

Every solved item is saved to `benchmarks/<suite>_solution.jsonl` and independently replayed with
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
| **Iter 2** | *(in progress)* | Strict `>` / `<` L0 margin proofs, cubic conjugate ($L^2+LR+R^2$) & $e_2$ multipliers, triple-product weights, multi-start `bound` optimizer | 326 (30.3%) | 142 (21.4%) | 68 | 30 | 81 | 507 ms |

### Leak-Free L1 Discovery Summary (`library/l1_lemmas.jsonl`)
- **22 reusable L1 lemmas** discovered and proved purely from L0 axioms (zero benchmark access):
  - 12 two- and three-variable homogeneous/ratio/radical bounds (e.g., $x/y + y/x \ge 2$, $(x+y)/\sqrt{xy} \ge 2$, Nesbitt $\ge 3/2$, AM-HM $\ge 9$, Engel $\ge 1$, cyclic pair ratio $\le 1/2$).
  - 10 univariate tangent-line bounds on $t > 0$ around $t = 1$ (e.g., $t^2 \ge 2t-1$, $t^3 \ge 3t-2$, $1/t \ge 2-t$, $1/(1+t) \ge 3/4 - t/4$, $t^2/(1+t) \ge 3t/4 - 1/4$, $\sqrt{t} \le (t+1)/2$).

---

## 5. Next Breakthroughs

1. **Iter 3 (Current Goal)**:
   - **Facial Reduction** in `sos.rs` (restrict PSD Gram matrices to the exact rational nullspace of equality points $x^*$) to unlock tight boundary-degenerate rational/polynomial inequalities.
   - **L1 Lemma Application in `prover`**: load `library/l1_lemmas.jsonl` and apply discovered univariate/2-var L1 lemmas (with L0 inline expansion) to reduce complex radical and rational goals.
2. **Next L0 Minimal Extensions**: `PowerRootLift` ($r^k - A = 0$ for cube/higher roots) and `CaseSplit` ($P \ge 0 \lor -P \ge 0$ for `abs(x)` and WLOG $a \ge b \ge c$).
3. **Phase 2**: Constants & RCF/PCF symbolic proving (Bauer-Muir, Euler, Creative Telescoping) and AI `Strategy` integration (MCTS / GNN / LLM) trained on `benchmarks/*_solution.jsonl`.
