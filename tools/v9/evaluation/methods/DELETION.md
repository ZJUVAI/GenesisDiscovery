# Learn how an edit changes a proof

## Study 251. Delete two indices

The [earlier search](REUSE.md#study-231-search-for-a-denominator)
failed all determinant and operator tasks. It saw individual entries.
Here it can also use answers for smaller objects. The search sees no
test answers. The [driver](deletion.py) supplies the operation group
and three possible deletions. The isolated [Rust learner](../../../../crates/discover/src/generalize/correction.rs)
fits a sum of at most two products of columns. It has no rules for
determinants or differential operators.

For matrices change one entry by a linear polynomial. Delete a row
and a column. For a product of weighted operators swap adjacent
unlike operations. Delete two operations. Options in each group
are the first pair, the last pair and the pair at the edit. Include
the original answer, index positions, operator types and increment.
We independently check all smaller answers before fitting. There
were 114 distinct parent and smaller inputs for determinants and
92 for operators. The cost of obtaining those proofs is real.
This experiment measures prediction, with no speed claim.

Use eight examples each at sizes two and three. Test eight each at
sizes four and five. Each column below adds features to its left.
Single signs use (−1)^b for a position or a type bit b. Pair signs
multiply two such signs. Multiply each sign by the edit increment,
which is one for a swap. The input design supplies this choice.

| Solved out of 16 | Entries | Deletions | Single signs | Pair signs |
|---|---:|---:|---:|---:|
| Determinant | 0 | 0 | 0 | 16 |
| Operators | 0 | 9 | 16 | 16 |
| Operators, reverse half the training swaps | 0 | 16 | 16 | 16 |

The determinant fit multiplies the increment by the deleted minor
and the sign (−1)^(i+j). For a swap let M be the answer after deletion.
Let b=1 if the first operation differentiates and b=0 otherwise.
The valid fit is (2b−1)M. The first fit without signs used M−2(1−b).
In training all length-three pairs started with differentiation.
At length two M=1. Thus the wrong formula fit all training examples.
It failed seven tests. Reversing the edit in every second training
example kept the budget fixed and broke this coincidence.

These are development cases. The driver supplies the three deletion
choices and the types. The search does not discover the meaning of
row deletion or operator composition. The two rules are classical.
The underlying steps differ. A determinant uses signs of permutations.
An operator swap uses the product rule. Both use the same learner.

## Study 252. Check the rule before using it

The [independent checker](../../../../crates/verify/examples/edit_replay.rs)
tests the terms of a fitted expression. It treats the old answer,
deleted answer and other two answers as independent symbols. It
accepts only the two specified edit types. The driver binds each
column and checks every predicted full answer separately with
[the operation verifier](../../../../crates/verify/src/families.rs).

For a determinant, a permutation term changes only if it uses the
edited cell. Removing that match leaves a permutation of the minor.
The removed inversions count matches northeast and southwest of the
cell. The row index counts northwest plus northeast. The column
index counts northwest plus southwest. The checker runs all eight
parity cases. For a swap apply D+a and X+b in both orders to f.
Here D means differentiation, X means multiplication by x and a,b
are constant in x. Expand by the product rule. The difference is
f or −f. Later linear operations preserve this difference up to
the same sign. The checker expands both orders and both index parities.

The local identity rejected the incorrect fit before the test answers
were used for selection. Taking the first valid fit gave 16/16 for
each operation. All unchanged parents failed. Sign errors, replacements
of the edited deletion by another column, empty proposals and invalid
indices failed. The universal reasoning uses the stated combinatorial
and linearity arguments. The code checks their local identities and
each complete instance. This is no claim of ten independent transfers.

Run from the root with the study 199 tools available.

```sh
cargo build --offline --release -p discover --bin correction
cargo build --offline --release -p verify --example edit_replay --example family_replay
python3 -I tools/v9/evaluation/methods/deletion.py
```

## Study 264. Check a chain without redoing each object

The audit found a gap in study 252. The local identity checked the
rule. A separate check still recomputed every changed answer from
the definition. The earlier driver connected the two checks.

The [chain reader](../../../../crates/verify/examples/edit_replay/chain.rs)
now checks that connection. Each root has a full symbolic proof.
Each edit references two earlier nodes. The checker compares the
actual inputs, finds the edit and reconstructs the deleted object.
It checks that the second reference has exactly this object. It checks
the learned terms against the local identity. Then it computes the
new answer from the two proved values and the edit. It does not call
the full evaluator on that child. The search cannot supply the
deletion location, the sign or a replacement value to the checker.
All references must point backwards. The example reader limits each
chain to 128 nodes. It adds no L0 inference rule.

The [driver](chains.py) learns the terms again on the small cases
from study 251. It uses six different roots for each operation.
At each matrix size four and five, change every entry once in row
order. For operators, start with all differentiations first. Exchange
neighbors until all differentiations come last. Each new object
becomes the parent of the next edit.

| Proof step | Chains | Edited objects | Damaged chains rejected |
|---|---:|---:|---:|
| Delete a row and column | 6 | 123 | 36 |
| Remove an adjacent unlike pair | 6 | 30 | 36 |

All 153 edited objects were distinct. The full checker independently
recomputed every value after the transport test. All agreed. The
controls changed a reference, the deleted object, the rule sign,
the answer, the edited input or the initial answer. This demonstrates
reuse of two local arguments within their respective operations.
It does not establish transfer between unrelated proof methods.

Run the study 252 builds and `python3 -I tools/v9/evaluation/methods/chains.py`.

## Study 265. Include all smaller proofs in the replay cost

Both arms verify the original and every edited answer. Direct replay
uses the original symbolic evaluator. The chain arm must additionally
read and prove each smaller object. Time includes the Rust process,
JSON input and checking. It excludes generation and training. Use
three chains per row. Average five copies per determinant batch and
30 per operator batch. The order is direct, chain, chain, direct.

| Object | Direct CPU ms | Chain CPU ms | Direct bytes | Chain bytes |
|---|---:|---:|---:|---:|
| Matrix 4 | 59.532, 59.264 | 26.089, 26.232 | 30,791 | 56,439 |
| Matrix 5 | 392.178, 439.184 | 120.147, 123.253 | 57,910 | 105,415 |
| Operators 4 | 6.600, 6.578 | 3.622, 3.613 | 7,591 | 13,167 |
| Operators 5 | 19.074, 18.909 | 7.960, 7.911 | 11,743 | 20,650 |

The [measurements](chain_cost.json) show less CPU but more input
for the original evaluator. Run
`python3 -I tools/v9/evaluation/methods/chain_cost.py`.

## Study 266. Verify by a complete grid of exact points

Each matrix entry and operator weight here is affine in p,q. At most
five factors occur. A determinant term has degree at most five.
The operations D and X act on a different variable, so each new
operation increases the parameter degree by at most one. The answer
vector contains exactly the 21 coefficients through degree five.

The [point checker](../../../../crates/verify/examples/edit_replay/points.rs)
evaluates at all nonnegative integer pairs with p+q ≤ 5. The products
binom(p,i) binom(q,j) for i+j ≤ 5 have a triangular evaluation matrix
with ones on the diagonal. Thus the 21 equalities prove an identity.
All operations use exact integers. Overflow or inputs outside this
class give no proof. Determinants use a subset recurrence. Operators
act on the coefficients of a monomial. The chain arm uses this new
step for every root and smaller object. Its edit rule stays unchanged.

| Object | Direct CPU ms | Chain CPU ms |
|---|---:|---:|
| Matrix 4 | 1.700, 1.491 | 8.913, 8.958 |
| Matrix 5 | 3.935, 3.959 | 16.689, 17.705 |
| Operators 4 | 0.349, 0.312 | 1.564, 1.234 |
| Operators 5 | 0.487, 0.464 | 1.963, 2.420 |

All 153 edited answers passed. All 72 damaged chains failed. The
[record](chain_points.json) reverses the CPU conclusion of study 265.
Use direct point checks for these inputs. Chains retain the explanation
of the change. They cost more to read and verify here. Add `--points`
to the two commands for studies 264 and 265.
