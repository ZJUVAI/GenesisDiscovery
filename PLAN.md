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

## 2. Current Verified Status (Benchmark v4: 3,812 / 5,000)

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

## 4. Future Tracks

- **L1 Lemma Closed-Loop Reuse**: Inject read-only replayed `library/l1_lemmas.jsonl` into `prover` (without `prover -> discover` dependency), retrieve by structure, instantiate, and inline L0 certificates.
- **Beyond Fixed-Arity Algebra**: Formal L0 rules and negative tests for symbolic exponents, transcendental functions ($\exp, \ln, \sin$), and arbitrary-dimension quantifiers.
- **External Kernel Export**: Compile L0 `ProofCert` DAGs into standalone Lean 4 proof terms.
- **Neuro-Symbolic Search**: Local small-model SFT/RL over `StepEnv` JSON-RPC for multi-step tactic guidance.
