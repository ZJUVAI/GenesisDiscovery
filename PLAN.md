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
- **Evidence Levels** (mutually exclusive): `proved`, `disproved`, `numeric`, `known`, `checked`,
  `unknown`.

```text
crates/
  expr/      # Safe AST (no eval), parser, BigRational, rational intervals, algebraic numbers, sparse polynomials
  proof/     # Certificate builder, root lifting, index relocation, exact linear/order/ideal elimination
  egraph/    # Optional egglog 3.0.0 bridge, demand-gated L0 rules, proof compatibility exports
  verify/    # 100% pure-Rust minimal L0 DAG & PCF verifier, VerifiedProof bindings
  prover/    # Untrusted symbolic solver, Strategy trait, SearchSession, sparse SOS, StepEnv JSON-RPC
  discover/  # Leak-free L1 lemma, parametric bound, evolutionary, and synthetic trace engines
  bench/     # CLI: validate | suites | run | replay | pcf-replay | discover | step-env | synth-data
ai/          # Optional neuro-symbolic search harness and vLLM client over StepEnv
benchmarks/  # Suites 0–6 JSONL + independently replayed *_solution.jsonl.gz (3,161 items)
library/     # Leak-free L0-verified L1 lemmas (107), PCFs (31), and parametric candidates (30)
results/     # Scoreboards, audits, and traces (git-ignored)
```

---

## 2. Current Verified Status (Phase 5 Complete, 2,478 / 3,161)

All archived solutions in `benchmarks/*_solution.jsonl.gz` pass 100% independent replay in
`crates/verify` with **0 false proofs** (`cargo fmt`, `cargo clippy -- -D warnings`, and release
workspace tests pass).

| Suite | Description | Items | Verified | Replay |
| :--- | :--- | ---: | ---: | ---: |
| **Suite 0** | Soundness & Counterexample Traps (incl. 5 intentional $0/0$ traps) | 200 | 195 disproved (97.5%) | 195/195 |
| **Suite 1** | Algebraic Identities & Equivalence | 200 | 200 proved (100.0%) | 200/200 |
| **Suite 2** | Competition Inequalities (Pure IneqMath) | 1,300 | 1,055 proved (81.2%) | 1,055/1,055 |
| **Suite 3** | Constants & Polynomial Continued Fractions (PCF / CMF) | 300 | 240 proved + 60 disproved (100.0%) | 300/300 |
| **Suite 4** | National & International Olympiad Inequalities | 500 | 346 proved (69.2%) + 2 disproved | 348/348 |
| **Suite 5** | Research-Level & Literature Inequalities | 500 | 270 proved (54.0%) | 270/270 |
| **Suite 6** | LIPS (ICLR 2025): `ChenNEQ` (41) + `MO-INT` (20) + `567NEQ` (100) | 161 | 110 proved (68.3%) | 110/110 |
| **Total** | **All Suites (0–6)** | **3,161** | **2,478 (2,221 proved + 257 disproved)** | **2,478/2,478** |

### Audit of Remaining 704 Unknowns (`results/p01/audit.json`)

Diagnostic stages (single direct-conversion stage per unknown real item):
- `within goal size budgets`: **273**
- `above SOS variable budget`: **129**
- `above SOS degree budget`: **85**
- `relation selection`: **42**
- `missing denominator guard`: **41** (36 excluding the 5 intentional Suite 0 $0/0$ traps)
- `free bound parameter`: **33**
- `polynomial conversion failed`: **31**
- `symbolic exponent`: **26**
- `root lifting failed`: **20**
- `polynomial equality`: **19**
- `absolute value`: **5**

Overlapping syntax features among the 704 unknowns: variable denominators (310), roots or
fractional powers (203), equality assumptions (180), nonconstant exponents (33).

---

## 3. Completed Milestones

| Milestone | Commit | Summary | Verified Total |
| :--- | :--- | :--- | ---: |
| **v0.1 → Iter 49** | `0092e56..13b59e3` | Pure-L0 Clarabel SDP + exact $LDL^T$, Facial Reduction, Titu/Cauchy/Hölder/AM-GM, Buffalo Way, tangent decomposition, `CaseSplitCert`, PCF/CMF kernel, leak-free L1/parametric/evolutionary discovery | 793 / 1,075 (v1) |
| **Bench v2** | `4d45bdc` | Expanded to 6 source-partitioned suites (3,000 items) with `.jsonl.gz` archives | 2,290 / 3,000 |
| **Iter 50** | `28e90bc` | Added Suite 6 LIPS (161 items); rational radical envelopes (`rad_env.rs`), constraint homogenization (`constraint_homog.rs`), rational cube-root Power Mean & Hölder | 2,415 / 3,161 |
| **v3 (P0+P1)** | `e6a97a0` | Fixed 4 kernel soundness bugs and removed interval-overlap bound fallback; extracted `crates/proof`; added `VerifiedProof`, Fourier–Motzkin (`order.rs`), Macaulay elimination (`linear.rs`), bounded Buchberger (`ideal.rs`), `SearchSession`, disjoint-block SOS (`reduction.rs`), automatic sign splits (`sign_search.rs`), and real algebraic numbers (`expr/src/algebraic.rs`) | 2,457 / 3,161 |
| **Phase 5 (5A–5C)** | *(working tree)* | Zero kernel changes (`crates/verify` untouched); Stage 5A (+9: `DomainObligation` escalation, adaptive algebraic-to-L0 & `DivPosFactor` radical equality, attained-witness separation, Ravi & parity lift), Stage 5B (+10: `sparse_sos.rs` high-var quadratic LDL^T/SDP, chordal clique SOS, $S_n$/$C_n$ rational orbit symmetry SOS), Stage 5C (+2: homog-free child SOS unlocking `mo_int_P10`, `local_bound.rs` subterm local bounding with 64-eval pruning); 0 regressions, 0 false proofs | **2,478 / 3,161** |

---

## 4. Phase 5: Core Symbolic Engine Upgrade Plan (Active)

**Scope**: Strengthen the deterministic pure-Rust proving engine (`expr`, `proof`, `prover`,
`bench`) without modifying L0 axioms in `crates/verify`. Deferred tracks (L1 lemma closed-loop
reuse, symbolic exponents/transcendentals, arbitrary-dimension quantifiers, L0-to-Lean export,
and AI training) stay out of scope for Phase 5.

**Crate Dependency Boundaries** (enforced via `cargo tree` checks in CI/verification):
- `verify` ↛ `proof`, `prover`, `discover`, `egraph`, `clarabel`, BLAS/C libs (100% pure Rust).
- `proof` ↛ `prover`, `discover`, `clarabel`, BLAS.
- `prover` ↛ `discover`, `egraph`.

### Stage 5A: Domain/Root Guards, Algebraic-to-L0 Plumbing & Wired Substitutions

Target bottlenecks: `missing denominator guard` (36 non-trap), `root lifting failed` (20),
`free bound parameter` (33), `relation selection` (42), and triangle/parity radical goals.

1. **Domain & Root Guard Escalation with Safe Certificate Import** (`crates/proof/src/facts.rs`,
   `crates/proof/src/roots.rs`, `crates/prover/src/reduction.rs`):
   - Define a narrow `DomainObligation { problem: Problem, required_sign: Sign }` interface owned
     by `proof` (keeping `proof` independent of `prover`).
   - Preserve exact predicate requirements (never accept `Ge` as `Ne`):
     - Root radicand: `Ge`; positive denominator / cancellation factor: `Gt`; negative
       denominator: `Gt` on its negation; nonzero denominator: `Ne` or strict sign.
     - Preserve `negative_product` sign-flip tracking and guard original syntactic denominators
       before any cancellation/simplification (e.g., `x/x`, `(x^2-1)/(x-1)`, `0/x`).
   - Escalate failed guards to a bounded helper in `prover` (ideal reduction + lightweight
     no-homog SOS) with hard recursion/scope guards:
     - Escalation depth `<= 1`, no nested escalation, no homogenization, no case splitting.
     - Reject circular obligations (a radicand's nonnegativity cannot use facts from its own lift).
     - Import via a strict validator in `proof`: exact goal/predicate match, assumption remapping,
       step relocation, radical-lift ordering, scope isolation, and atomic rollback on failure.

2. **Adaptive Algebraic-Number-to-L0 Certification** (`crates/expr/src/algebraic.rs`,
   `crates/proof/src/facts.rs`, `crates/prover/src/bound_rel.rs`, `crates/bench/src/runner.rs`):
   - **Exact-root compatibility**: `crates/verify/src/checker.rs` already accepts `Fact::Eq` in
     `L0Rule::DivPosFactor` ($m \cdot q = 0 \land m > 0 \implies q = 0$). Keep the `c > 0`
     safeguard (never cancel by $S_k(0,0) = 0$) and add an independent replay test for exact
     rational roots (e.g., $\sqrt{4} = 2$).
   - **Adaptive rational bracketing**: Replace the fixed 12-iteration loop in
     `CertBuilder::bound_constant_roots` with adaptive refinement driven by the target gap
     (up to 64 iterations, 512-bit rational endpoints, retaining the 6-lift and 128-bit radicand
     caps). Refine in search only and emit L0 `DivPosFactor` steps only for the final selected
     brackets.
   - **Complete L0 positive radical equality path**: For positive radical equalities such as
     $\sqrt{2}\sqrt{3} = \sqrt{6}$, $\sqrt{9/2} = \frac{3}{2}\sqrt{2}$, and
     $\sqrt{3+2\sqrt{2}} = 1+\sqrt{2}$:
     1. Lift each radical with `RadicalNonNeg` ($> 0$ for positive radicands) and `RadicalEq`.
     2. Prove $A > 0, B > 0$ and the geometric sum $S_k(A,B) = \sum_{j=0}^{k-1} A^j B^{k-1-j} > 0$.
     3. Prove $A^k - B^k = 0$ via `PolyIdentity` over the lifted radical equations.
     4. Apply `DivPosFactor` on `Fact::Eq(A^k - B^k)` and `Fact::Gt(S_k(A,B))` to derive
        `Fact::Eq(A - B)`.
     Keep untrusted `expr::Algebraic` comparisons strictly outside proof acceptance; only a
     replayed L0 certificate establishes `proved`.
   - **Attained-optimum separation in `bound_rel.rs`**: Use `expr::Algebraic` for exact candidate
     deduplication/ordering during search, and reuse the L0 radical equality prover in
     `bench::bound_constants_equal`. Separate universal bounds from optimality: in Phase 5,
     certify optimality **only for attained optima** (proved universal inequality plus an exact
     admissible equality witness satisfying every assumption, strict inequality, and denominator
     guard); unattained sharp bounds (e.g., $x > 0 \implies x \ge 0$) report `proved` for the
     universal bound with optimality marked unverified.

3. **Wire Existing Transformations into `BaselineStrategy`** (`crates/prover/src/search.rs`,
   `crates/prover/src/holder.rs`, `crates/prover/src/step_env.rs`):
   - Wire Ravi substitution (`a = y+z, b = z+x, c = x+y` with inverse `x = (b+c-a)/2`, etc.) from
     `step_env.rs` into `BaselineStrategy`, proving the required signs of `x, y, z` from the
     triangle assumptions, handling weak/degenerate triangles and denominator guards, and
     converting the child certificate back onto the original variables via inverse substitution
     and independent replay (`replay_ravi_cert`).
   - Add odd-part parity rearrangement in `holder::prove_via_square_lift`: for a goal split into
     $L_{\text{even}} + L_{\text{odd}} \ge R_{\text{even}} + R_{\text{odd}}$ (e.g. grouping
     radical vs rational terms), rearrange to $A \ge B$ where both $A \ge 0$ and $B \ge 0$ are
     explicitly proved in L0 before applying `NonNegSquareDiff` ($A^2 - B^2 \ge 0 \implies A \ge B$,
     preserving strictness for `>`).

### Stage 5B: Scalable Sparse & Symmetry-Reduced SOS

Target bottlenecks: `above SOS variable budget` (129) and `above SOS degree budget` (85).
**Pre-work**: Profile clique sizes, estimated Gram dimensions, and exact $S_n$/$C_n$ symmetry
groups across the 214 budget-capped unknowns to calibrate budgets before implementation.

1. **Shared-Variable Chordal / Correlative Sparsity SOS** (`crates/prover/src/reduction.rs`,
   `crates/prover/src/sos.rs`):
   - Build the variable co-occurrence graph from the **full SDP identity** (target polynomial,
     all active inequality and equality multipliers, and selected multiplier bases).
   - Compute a bounded chordal extension (min-degree elimination ordering) and extract maximal
     cliques $C_1, \dots, C_m$.
   - Formulate one Clarabel SDP with one PSD Gram block $Q_i \succeq 0$ per clique and **joint
     global affine coefficient matching** $\sum_i [m](z_i^\top Q_i z_i) + \dots = [m]p$ for every
     monomial $m$ (including constants and zero-coefficient cross terms).
   - Recover exact rational matrices jointly satisfying the global identity, independently verify
     exact rational $LDL^\top$ PSD per block (permitting zero pivots when the corresponding
     residual row and column are identically zero; rejecting negative pivots, nonzero-residual
     zero pivots, or bit overflow), and emit a standard L0 `PolyIdentity` + `SquareNonNeg`
     certificate. Document that sparse SOS is incomplete and falls back cleanly to other
     strategies or `Unknown`.

2. **Symmetry-Reduced SOS via Rational Orbit Constraints ($S_n$ and $C_n$)** (`crates/prover/src/sos.rs`):
   - Check exact permutation invariance of the **entire SOS problem**: target polynomial,
     assumption set (including strictness), multiplier family and degrees, radical lifts, and
     monomial basis. Distinguish cyclic ($C_n$) from full symmetric ($S_n$) invariance.
   - **Never restrict the square basis to invariant polynomials** (e.g., $(x-y)^2$ is $S_2$-invariant
     but requires the anti-invariant factor $x-y$), and avoid complex Fourier coordinates for $C_n$.
   - Impose **rational permutation-orbit equality constraints** $Q_{\pi(i),\pi(j)} = Q_{ij}$ on a
     group-stable monomial basis—and across permuted multiplier blocks when $\pi$ exchanges two
     inequality assumptions—preserving all nontrivial representation components, solve the
     reduced orbit-variable SDP in Clarabel, recover a rational Gram matrix in the original basis,
     factor via exact rational $LDL^\top$, and emit standard L0 `SquareNonNeg` terms.

### Stage 5C: Subterm Local Scaling & Multi-Step Degree Reduction

Target bottlenecks: `within goal size budgets` (273) and Suite 6 high-degree rational/radical sums.

1. **Homogenization-Free Child SOS Path** (`crates/prover/src/sos.rs`, `crates/prover/src/holder.rs`):
   - Ensure lifted radical subgoals (e.g., 4-variable symmetric degree-4 reductions such as
     `mo_int_P10`, used only as a regression test and never by ID in search) try
     homogenization-free SOS first and enforce the certificate import contract (no child
     `Homogenization` metadata, no `HomogUnit`, valid step relocation and assumption mapping).

2. **Subterm-Level Local Bounding & Composition** (`crates/prover/src/multistep.rs`,
   `crates/prover/src/cauchy.rs`, `crates/prover/src/holder.rs`):
   - For multi-term sums $\sum_i f_i \ge T$ whose cleared-denominator degree exceeds the SOS cap,
     generate bounded local bounds $f_i \ge b_i$ (AM-GM, weighted Cauchy/Titu, Hölder, radical
     envelopes) and compose $\sum_i (f_i - b_i) + (\sum_i b_i - T) \ge 0$ via `AddNonNeg` and
     `PolyIdentity` with explicit denominator guards, weight-sign tracking ($w < 0$ reverses bound
     direction), and strictness preservation.
   - **Evidence-safe numerical pruning**: Use a deterministic evaluation-count cap (not a
     wall-clock cutoff) on admissible domain samples. Numerical failure only discards/deprioritizes
     the candidate intermediate inequality and **never** marks the original goal `disproved`.
   - Control combinatorial branching via per-term, total-candidate, beam-width, depth, and
     residual-SOS caps, plus scope-keyed memoization in `SearchSession`.

### Phase 5 Resource Budgets (Initial Caps, Calibrated per Stage)

All strategies consume a shared per-problem budget and enforce caps before allocation; exhaustion
leaves the builder valid and returns `Unknown`.

| Resource | Initial Cap | Resource | Initial Cap |
| :--- | ---: | :--- | ---: |
| Guard escalation depth / attempts | 1 / 8 | Sparse variables / cliques / clique size | 16 / 12 / 5 |
| Guard helper vars / degree | 4 / 4 | Monomial basis per PSD block | 128 |
| Algebraic refinement iterations | 64 per root | Total independent Gram entries | 50,000 |
| Algebraic endpoint bit-width | 512 bits | Exact rational coeff bit-width | 2,048 bits |
| Local candidates per term / problem | 8 / 64 | Local beam width / depth / residual SOS | 8 / 2 / 8 |
| Numerical pruning evals per candidate | 64 | — | — |

### Phase 5 Verification, Negative Tests & Acceptance Criteria

1. **Required Unit & Adversarial Tests**:
   - **5A**: $\sqrt{4}=2$ exact replay; $\sqrt{x^2}=x$ (unrestricted $x$, no false proof);
     $\sqrt{2}\sqrt{3}=\sqrt{6}$ (proved) vs $\sqrt{2}\sqrt{3}=-\sqrt{6}$ (rejected); $x^2$ denom
     at $x=0$ (rejected); circular radical nonnegativity obligation (rejected); weak/degenerate
     triangle Ravi substitution (domain preserved); $x > 0 \implies x \ge 0$ (no attained-optimum
     claim); certificate mutation and scope-leakage rejection.
   - **5B**: $(x-y)^2$ under $S_2$ (preserves anti-invariant square); $(x-y)^2 + (y-z)^2$
     overlapping cliques (exact global coefficient matching); symmetric target with asymmetric
     assumptions (symmetry reduction rejected); cyclic non-symmetric input ($C_n$ only); singular
     / rank-deficient PSD block (exact recovery or clean fallback).
   - **5C**: Negative weight flipping local bound direction; strict goal requiring strict
     contribution; homogenization-free child import (`mo_int_P10` regression); budget exhaustion
     returning `Unknown`.
2. **Build, Lint, Test & Dependency Checks**:
   - `cargo fmt --all -- --check`
   - `cargo clippy --workspace --all-targets -- -D warnings`
   - `cargo test --release --workspace` and independent `cargo test --release -p verify`
   - `cargo tree -p verify` confirms zero C/BLAS/Clarabel/`proof`/`prover` edges; `cargo tree -p proof`
     confirms no `prover`; `cargo tree -p prover` confirms no `discover`/`egraph`.
3. **Paired Benchmark & Replay per Stage (5A → 5B → 5C)**:
   - Explicitly rebuild `cargo build --release -p bench` before running.
   - Run `OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 target/release/bench suites benchmarks --threads 32 --out-dir results/phase5/<stage>`.
   - Compare per-ID evidence against **both** v3 (2,457 / 3,161) and the immediately preceding
     stage: **0 regressions** (previously `proved` stays `proved`, `disproved` stays `disproved`),
     **0 known-invalid proofs accepted**, positive net gain or documented capability test per
     stage, and report total runtime, median/p95 problem time, timeouts, and certificate sizes.
   - Independently replay every newly generated `.jsonl.gz` via `bench replay` and `bench pcf-replay`
     (100% replay pass, verified ID completeness) before updating `benchmarks/*_solution.jsonl.gz`.

---

## 5. Deferred Tracks (Post-Phase 5)

- **L1 Lemma Closed-Loop Reuse**: Inject read-only replayed `library/l1_lemmas.jsonl` into
  `prover` (no `prover -> discover` crate dependency), retrieve by structure, instantiate, and
  inline L0 certificates.
- **Beyond Fixed-Arity Algebra**: Formal L0 rules and negative tests for general symbolic
  exponents, transcendental functions ($\exp, \ln, \sin$), and arbitrary-dimension quantifiers.
- **External Kernel Export**: Compile L0 `ProofCert` DAGs into standalone Lean 4 proof terms.
- **Neuro-Symbolic Search (ICML Paper 1)**: Local `Qwen3.5-2B` SFT/RL over `StepEnv`
  (latest measured `MinimalLeafStrategy` baseline: 440 → 587/1,300 on Suite 2, 204 → 239/500 on
  Suite 4, 172 → 225/500 on Suite 5 with 0% false proofs; full results tracked in `results/`).
