# GenesisDiscovery Plan

Pure-Rust engine for **proving** and **discovering** mathematical equations and inequalities,
built around a minimal trusted L0 verifier (`crates/verify`) and an untrusted symbolic solver
(`crates/prover`).

Archives: Python v1 constants engine on `legacy-python-2026-12` (`b68a60f`); pre-rewrite work on
`legacy-2026-11` (`b7f3128`).

---

## 1. Core Principles & Workspace Layout

- **Minimal Trusted Kernel (`crates/verify`)**: 100% pure Rust, zero C dependencies, zero FFI.
  Replays 16 L0 atomic rules (ordered field arithmetic, $P^2 \ge 0$, polynomial ideal identity,
  strict denominator guards, `NonNegSquareDiff`, `RadicalLift`, `Homogenize` with domain and
  origin checks, `CaseSplitCert`, exact rational/interval counterexamples). Only `verify` can
  construct `VerifiedProof` / `VerifiedCounterexample`. **False proof red line = 0%.**
- **Strict Separation (de Bruijn)**: `prover`, `proof`, `egraph`, `discover`, and any future AI
  policy are untrusted. Every accepted `proved` or `disproved` result must replay against the
  original statement in `verify`.
- **Crate Dependency Boundaries**:
  - `verify` ↛ `proof`, `prover`, `discover`, `egraph`, `clarabel`, BLAS/C libs.
  - `proof` ↛ `prover`, `discover`, `clarabel`, BLAS.
  - `prover` ↛ `discover`, `egraph`.
- **Evidence Levels** (mutually exclusive): `proved`, `disproved`, `numeric`, `known`, `checked`,
  `unknown`.

```text
crates/
  expr/      # Safe AST (no eval), parser, BigRational, rational intervals, algebraic numbers, sparse polynomials
  algebra/   # Untrusted exact matrix and polynomial algorithms for proof search
  proof/     # Certificate builder, root lifting, index relocation, exact linear/order/ideal elimination
  egraph/    # Optional egglog 3.0.0 bridge, demand-gated L0 rules, proof compatibility exports
  verify/    # 100% pure-Rust minimal L0 DAG & PCF verifier, VerifiedProof bindings
  prover/    # Untrusted symbolic solver, Strategy trait, SearchSession, sparse/symmetry SOS, StepEnv JSON-RPC
  discover/  # Leak-free L1 lemma, parametric bound, evolutionary, and synthetic trace engines
  bench/     # CLI: validate | suites | run | replay | pcf-replay | discover | step-env | synth-data
ai/          # Optional neuro-symbolic search harness and vLLM client over StepEnv
benchmarks/  # Suites 0–6 JSONL (5,000 deduplicated items); local *_solution.jsonl.gz are git-ignored
library/     # Leak-free L0-verified L1 lemmas (107), PCFs (31), and parametric candidates (30)
results/     # Scoreboards, audits, and traces (git-ignored)
```

---

## 2. Archived V4 Results (3,812 / 5,000)

All 5,000 items pass syntax and interval-probe validation with zero errors. All 3,812 local
certificates (`benchmarks/*_solution.jsonl.gz`, git-ignored) pass 100% independent replay in
`crates/verify` with **0 false proofs** (`--timeout 60`, 32 threads).

| Suite | Description | Items | Verified | Replay |
| :--- | :--- | ---: | ---: | ---: |
| **Suite 0** | Soundness & Counterexample Traps (incl. 5 intentional $0/0$ traps) | 300 | 295 disproved (98.3%) | 295/295 |
| **Suite 1** | Algebraic Identities & Conditional Equivalence | 300 | 300 proved (100.0%) | 300/300 |
| **Suite 2** | Competition Inequalities (IneqMath: `prove`, `bound`, `relation`) | 1,850 | 1,356 proved (73.3%) | 1,356/1,356 |
| **Suite 3** | Constants & Polynomial Continued Fractions (PCF / CMF) | 400 | 320 proved + 80 disproved (100.0%) | 400/400 |
| **Suite 4** | National & International Olympiad Inequalities (incl. Bottema) | 800 | 619 proved (77.4%) + 2 disproved | 621/621 |
| **Suite 5** | Research-Level & Literature Inequalities (SOS, PSD, Classical) | 800 | 553 proved (69.1%) | 553/553 |
| **Suite 6** | LIPS (`lips_iclr2025`: 161, 110 proved) + `567NEQ` PDF originals (`567_neq_pdf`: 389, 177 proved) | 550 | 287 proved (52.2%) | 287/287 |
| **Total** | **All Suites (0–6)** | **5,000** | **3,812 (3,435 proved + 377 disproved, 76.2%)** | **3,812/3,812** |

---

## 3. Completed Milestones

| Milestone | Summary | Verified Total |
| :--- | :--- | ---: |
| **v0.1 → Iter 49** | Pure-L0 Clarabel SDP + exact $LDL^\top$, Facial Reduction, Titu/Cauchy/Hölder/AM-GM, Buffalo Way, tangent decomposition, `CaseSplitCert`, PCF/CMF kernel, leak-free discovery | 793 / 1,075 (v1) |
| **Bench v2 & Iter 50** | Source-partitioned suites + Suite 6 LIPS (161); rational radical envelopes (`rad_env.rs`), constraint homogenization, cube-root Power Mean & Hölder | 2,415 / 3,161 |
| **v3 (P0+P1)** | Fixed 4 kernel soundness bugs; extracted `crates/proof`; added `VerifiedProof`, Fourier–Motzkin (`order.rs`), Macaulay/Buchberger elimination, `SearchSession`, disjoint-block SOS, automatic sign splits, and `expr::Algebraic` | 2,457 / 3,161 |
| **Phase 5 (5A–5C)** | Zero kernel changes; `DomainObligation` escalation, adaptive algebraic-to-L0 & `DivPosFactor` radical equality, attained-witness separation, Ravi & parity lift, high-var quadratic/chordal/$S_n$/$C_n$ symmetry SOS (`sparse_sos.rs`), local bounding (`local_bound.rs`), cooperative `--timeout 60` | 2,478 / 3,161 |
| **Bench v4 & Engine Polish** | 5,000-item round-count suites (incl. 389 real `567NEQ` PDF originals in Suite 6 = 550); paired-variable symmetry SOS ($S_k^{\text{pair}}$/$C_k^{\text{pair}}$ with atomic box-product orbits), guarded rational explicit substitution (`reduction::substitute`), Gauss–Newton equality-manifold projection (`bound_rel.rs`), cooperative deadline propagation; Codex 6.3 Astra review passed (0 P0, all P1/P2 fixed); `.jsonl.gz` solutions purged from git history (31 MB → 1.4 MB) and kept local | **3,812 / 5,000** |

---

## 4. V5 proof engine

The final run on 5,000 inputs took 522.314 seconds with 40 workers and a cooperative
60-second budget. All 3,873 certificates passed replay. No false proofs or regressions
were detected. The last two complete runs solved the same items.

| Suite | Proved | Disproved | Unknown | Added proofs |
| --- | ---: | ---: | ---: | ---: |
| 0 | 0 | 295 | 5 | 0 |
| 1 | 300 | 0 | 0 | 0 |
| 2 | 1,370 | 0 | 480 | 14 |
| 3 | 320 | 80 | 0 | 0 |
| 4 | 619 | 2 | 179 | 0 |
| 5 | 599 | 0 | 201 | 45 |
| 6 | 288 | 0 | 262 | 1 |
| Total | 3,496 | 377 | 1,127 | 60 |

The solved fraction is 77.46%. The targets of 80% overall and 60% on Suite 6
remain open. Of 197 proved bounds, 167 have verified equality witnesses.
All 42 domain diagnostics passed independent replay against the original inputs.
Five are from Suite 0, 36 from Suite 2 and one from Suite 4.

V5 preserves the original portfolio. The baseline strategy calls the bounded planner when
the portfolio leaves a non-strict inequality open. The minimal leaf strategy does not use
the planner. The discovery crate and the benchmark inputs remain unchanged.

| Component | Implemented behavior | Current limit |
| --- | --- | --- |
| Expressions | Share syntax nodes and polynomial views within a search. Keep original domain conditions. | Scalar lowering only. Other shapes return an error. |
| Domain | Replay a rational assignment that violates a necessary domain condition. | Probe at most 27 grid points. Absence of a witness gives no domain guarantee. |
| Algebra | Exact division, GCD, square factors, rank, nullspace, rational and real algebraic LDL decomposition. | General algebraic matrix results are search candidates. Proofs still need L0 reconstruction. |
| Nonnegativity | Complete squares with lifted roots, compare nonnegative sides, cancel strictly positive factors, and use Bernstein coefficients on rational boxes. | The box basis has at most 256 terms. Each closed branch must replay. |
| SOS | Use a shared numerical backend interface, bounded extra rational repair attempts, projected Newton support and a reduced Gram basis under equalities. | The Newton filter uses axis and pair projections. The quotient method uses explicit equality multipliers. |
| Planning | Try checked reductions, substitutions, bounds, case splits and leaf proofs with a shared budget. | Default depth 4, width 8 and 128 states. The verifier limits nested case splits to 6. |
| Bounds | Check stored equality witnesses during solution replay and probe a rational grid after proof. | A bound without a witness has no certified attainment. Limit sequences are deferred. |

All successful transformations must produce a certificate for the original problem.
The verifier has no dependency on the algebra crate or the SDP backend. A domain
violation keeps the evidence level `unknown`. It never counts as a counterexample.

### Reproduction

Use a separate output directory for each run. Keep OpenBLAS and OpenMP at one thread.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cargo build --release -p bench --bin bench --example audit_unknown --example trace_search
target/release/bench suites benchmarks --threads 40 --timeout 60 --out-dir results/v5/verified
target/release/examples/audit_unknown benchmarks results/v5/verified > results/v5/verified-audit.json
python3 tools/compare_runs.py results/review-2f41435-173828 results/v5/verified
python3 tools/ablate_planner.py results/review-2f41435-173828/audit.json
```

The comparison needs the local baseline rows. It checks the suite, item ID, task,
evidence counts and replay totals. Use the same input revision for both runs.
The ablation script runs the planner alone on the baseline's open proof tasks.
It then disables one feature at a time on the successful subset. The subsets overlap.

### Controlled checks

The 40-thread V4 baseline on revision `2f41435` produced 3,436 proofs, 377 disproofs
and 1,187 unknown results. The current verifier replayed all 3,813 saved results.
This baseline differs by one proof from the older 32-thread archive above.

The isolated planner proved 54 of 1,003 previously open `prove` tasks. The original
portfolio and outer bound and relation selection were inactive in this test.
Of those 54 proofs, 42 failed without box reasoning, 24 failed without splitting,
four failed without radical comparison and three failed without positive multipliers.
The three multiplier cases are equivalent forms of the Motzkin polynomial.

On the 60 newly proved inputs of the second full run, the original portfolio with
extra SOS repair proved four. The portfolio with the planner and original SOS
repair proved 56. These sets were disjoint. With both changes disabled all 60
remained unknown. The paired tests measure only the gains in this run.

### Remaining work

Track performance on independent problem families. Quantify the effect of each new
reduction before removing a legacy strategy. Extend the certificate path for arbitrary
algebraic pivots, full real-root sign partitions and proofs of unattained bounds.
Keep discovery work outside the V5 proof engine.

## 5. Deferred tracks

- **L1 Lemma Closed-Loop Reuse**: Inject read-only replayed `library/l1_lemmas.jsonl` into `prover` (without `prover -> discover` dependency), retrieve by structure, instantiate, and inline L0 certificates.
- **Beyond Fixed-Arity Algebra**: Formal L0 rules and negative tests for symbolic exponents, transcendental functions ($\exp, \ln, \sin$), and arbitrary-dimension quantifiers.
- **External Kernel Export**: Compile L0 `ProofCert` DAGs into standalone Lean 4 proof terms.
- **Neuro-Symbolic Search**: Local small-model SFT/RL over `StepEnv` JSON-RPC for multi-step tactic guidance.
