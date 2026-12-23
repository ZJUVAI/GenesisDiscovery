# GenesisDiscovery

## Architecture

The engine separates statement semantics, proof search and verification.

| Component | Responsibility |
| --- | --- |
| `expr` | Parse terms, define statements and provide the optional `Lower` interface for structured inputs. |
| `algebra` | Compute with exact fields, isolated real roots, polynomials and matrices. |
| `prover` | Search for proofs and counterexamples. |
| `proof` | Build a directed acyclic graph of proof steps. Reuse a step only when its goal and context match. |
| `verify` | Reconstruct each rule's premises and check the evidence against the expected statement. |
| `bench` | Run the suites, record evidence and replay saved certificates. |

### Extension interfaces

- [`expr::logic::Lower`](crates/expr/src/logic.rs) translates a source object into a
  `Statement` with typed variables, assumptions and a goal. The caller controls
  this translation. It must preserve the source meaning and domain conditions.
  Use `derive` and `check_source` for structured inputs such as `Limit` or `Gram`.
  For a `Statement`, call `prove` or `evaluate` directly.
- [`Theory`](crates/prover/src/engine/policy.rs) proposes actions for a
  `Goal`. The registry collects proposals in order, then adds the fallback
  policy's actions. The [built-in theories](crates/prover/src/search/theories.rs)
  group 76 arithmetic actions into 16 modules.
- [`Run`](crates/prover/src/engine.rs) manages recursion, budgets and proof
  construction. A counterexample to a subgoal stays local to that subgoal.
  [StepEnv](crates/prover/src/step_env.rs) exposes individual actions over JSON.

In the [extension test](crates/prover/tests/modules.rs), `Lower` translates
`IntervalOrder(a, b)` to `a <= b` over real x. The `ThroughZero` theory
proposes `a <= 0` and `0 <= b`. Both subgoals require independent evidence.

### Verification

The pure Rust verifier has no dependency on search or numerical solvers.
Floating-point calculations can propose candidates. Acceptance uses exact
arithmetic. Replay reports the strongest
verification procedure used by the proof.

| Profile | Checks |
| --- | --- |
| `minimal_l0` | Ordered-field rules, exact arithmetic and domain guards |
| `scoped_logic` | Logical rules, variable scopes and restricted sorts |
| `real_closed_field` | Sturm sign partitions or real quantifier elimination |

Polynomial continued fractions (PCF) use a separate verifier. An undefined
conclusion at an admissible point remains unknown in the suite report.

## Validation

One release run used 40 workers, one BLAS thread and a cooperative 60-second
deadline per item on a shared host. A running action can finish after the deadline.

| Suite | Inputs | Proved | Disproved | Unknown |
| --- | ---: | ---: | ---: | ---: |
| 0 · Soundness | 300 | 0 | 295 | 5 |
| 1 · Algebraic identities | 300 | 300 | 0 | 0 |
| 2 · IneqMath | 1,850 | 1,375 | 0 | 475 |
| 3 · Constants and PCF | 400 | 320 | 80 | 0 |
| 4 · Olympiad | 800 | 634 | 2 | 164 |
| 5 · Research | 800 | 606 | 0 | 194 |
| 6 · LIPS and 567NEQ | 550 | 294 | 0 | 256 |
| **Total** | **5,000** | **3,529** | **377** | **1,094** |

- **Performance** — Wall time was 440.641 seconds. Peak resident memory was
  2.65 GiB. Nine items exceeded 60 seconds. The slowest took 63.208 seconds.
- **Replay** — All 3,906 records matched their source statements and passed
  independent replay. The archive contained 3,193 L0 proofs, 16 sign partitions,
  297 exact counterexamples and 400 PCF records. The run reported zero false proofs.
- **Domains** — All 4,600 interval probes passed. The audit verified 42 domain
  failures among the unknown results.
- **Tests** — 161 passed and none failed. One fixture generator was ignored.
  Formatting, Clippy and all nine [example replays](examples/v6/README.md) passed.
