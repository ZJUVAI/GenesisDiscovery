# Study 322. Which answers depend on the problem?

The [inventory](INVENTORY.md) counted accepted inputs. The next
question is whether one proof can be attached to a different
input. The [audit](proof_binding.py) runs all 30 readers. An
optional output from [Rust replay](../../crates/verify/examples/v8_replay.rs)
pairs witnesses with goals only after the entire batch passes.
The audit reconstructs the original goal digests for all 70
interfaces. The sample for each proof step follows the order in
the review table. Prefer catalog bindings when available. Order
the goals by serialized size, then by digest and source key.
Compare the shortest with the longest eligible example.
No pairing is selected by its outcome.

The verifier reads each original goal and witness on its own.
Catalog cases keep the original row binding. Then exchange the
witnesses and repeat. A format error or crash fails the audit.
A wrong proof must fail the mathematical check.

Two general binomial rules use one witness each across all
their inputs. Swapping equal witnesses cannot test binding.
Keep the rule and exchange the claimed rational parts instead.
The uniform error bound also needs care. A path that proves
104 places works for a request for five. The shorter proof
fails at 104 places. A valid stronger proof is useful evidence.

## Finite operations

The audit checks the original [source lock](evaluation/methods/frozen.json)
before reading the 40 finite tasks. It replays one saved order
and tries each answer against every task. All 40 correct pairs
passed and all 1,560 other pairs failed. The ten mathematical
operations have four cases each. They use separate functions in
[the checker](../../crates/verify/src/families.rs). The shared
interpolation method still explains all query costs, as shown in
[study 200](evaluation/methods/RESULTS.md#study-200-check-the-source-of-the-result).

## Limits

A swapped answer can fail even when two statements follow by
substitution in one general formula. Different code paths can
also implement the same mathematics. The test measures statement
binding. It cannot decide the number of independent families,
proof templates or transfer groups.

## Results and reproduction

All 54 original replays in the 27 review rows passed. Of 54
cross-checks, 53 failed and one stronger tail proof passed.
The [record](proof_binding.json) stores the selected identifiers,
goal and witness digests and results. The final four flags per
row correspond to the two originals followed by the two swaps.
The finite section stores four pairs of digests per operation.

Build the readers as in [the feedback audit](FEEDBACK.md).
Also build the finite checker and run these commands.

    cargo build --offline --release -p verify --example family_replay --example v8_replay
    python3 tools/v9/test_inventory.py
    python3 -I tools/v9/proof_binding.py
