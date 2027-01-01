# Reusable proof methods

## Study 444. Replay at the level of a proof operation

A proof template here is a mathematical argument with variable inputs,
a defined obligation and a reusable checker. Count the argument once.
Require at least two different accepted goals and a negative test.
Changing the order, bound, target constant or coefficient earns no
additional credit. Several proofs can use the same earlier lemma.
A rule implemented in a checker can predate the learner.

The [first inventory](INVENTORY.md) grouped the series and related
batch modes into 27 candidates. The [binding test](PROOF_BINDING.md)
supplied a pair of inputs for each. This review uses 19 groups for
those candidates. It combines direct primitive checks, transports,
differential product laws, tail bounds, factor orders and sample rank
checks where the same mathematical step could account for two results.
The ten finite operations add six groups. Six later arguments have
their own replay. The initial result was **31 reviewed proof operations** under
this definition. The first identifier on each row supplies repeat
evidence. The others do not increase the count.

| Replay identifiers | Obligation that distinguishes the proof |
|---|---|
| search binomial binomial_log odd | Differentiate a proposed primitive and check its domain and endpoints |
| square | Match the coefficient ratio of the square of an integral and its first term |
| transport integer_shift | Transfer a proved sum with a rational boundary term |
| product | Prove a coefficient convolution for the product of two sums |
| reuse | Check an integer combination of logarithms by a multiplicative identity |
| ladder | Reduce the power in an angle integral using a recurrence and initial values |
| harmonic | Split harmonic weights and check the principal angle evaluation |
| harmonic_path | Count the words that arise from splitting an iterated integral |
| harmonic_ode sample_power | Apply the product rule to obtain a coefficient equation |
| wz | Sum a two-index difference and verify the boundary conditions |
| catalog_tail tail_uniform | Control the uncomputed tail by a bound on its terms |
| modular_series | Follow a modular transformation with the required root choices |
| series_product grouping | Determine the factors of a shift ratio and compare their orders |
| trace_decide | Constrain possible powers using the denominators of quadratic traces |
| sample_state | Eliminate a hidden state with a linear relation between observations |
| order_profile | Find all exceptional parameters by common factors and real root counts |
| sample_optimum Path Maximum | Prove a global bound and verify attainment or approach to it |
| relative simplex | Establish uniqueness of polynomial data by rank and normalization |
| log_series | Extend a recurrence by checking a transient and one full period |
| Sets | Split independent sets on a vertex and remove forbidden neighbors |
| Operators | Move differentiation past multiplication and include the commutator |
| Rotations Signs | Count rotation classes by averaging fixed words. A finite expectation gets no extra credit |
| Jobs | Use adjacent exchanges to justify a global schedule |
| Distance | Remove orthogonal projections and compute the squared residual |
| Determinant Area | Expand by signed minors. Triangle determinants get no separate credit |
| affine_cone | Combine affine assumptions with nonnegative weights and replay the L0 proof |
| tree_boundary | Compare deletion profiles at every interface state and exclude tree isomorphism |
| walk_matrix | Close the recurrence at the first repeated cost matrix up to a common shift |
| star_rule | Isolate a single positive state on a face and remove its weight |
| star_dual | Exclude all extra support by a strict separating sum and prove uniqueness by rank |
| beta_reduce | Use the derivative recurrence at a zero denominator to recover a coefficient |
| distance_border | Cover all probes by disjoint prefix intervals with a tie on each |
| distance_replay | Prove separation by moment residues, exact minima and exclusion of the remaining gap |
| local_forms | Combine signed squares by vertex and bound their total weight by a cut obstruction |

### What was checked

The [bundle](template_bundle.json.gz) contains the 54 original batch
examples and all 40 finite operations with their witnesses. Five
pairs in the earlier sample could take different branches of one
checker. The supplement selects two goals with the same branch by
sorting the goal and witness digests. It checks the angle, forced
trace, logarithm, factor-order and quadratic minimum branches.
These 10 applications can repeat examples in the first sample.
They give no additional count. The six other readers use existing
public data plus [two affine proofs](template_affine.json).

For the original controls the one stronger bound still applies to
a weaker request. Swapping two identical rules is tested by changing
the rational part of the goal. The finite operations use the entire
40 by 40 matrix of possible pairings. The later checks change
individual terms, remove a state or use identical trees. A tree
must have the same four profiles as its partner and a different
shape. The two beta examples use a zero denominator at indices
zero and 31. The coefficient check covers the requested finite
range.

### Limits and reproduction

The grouping is a mathematical review. Code checks coverage and
replay. It cannot prove that the classification is unique. For
example, a broader classification could combine operator commutation
with differential product laws, or separating sums with affine
implication. Under both mergers the count falls to 29. The project
still needs evidence about which methods the learner itself can
extract. The count gives no formula, family or held-out group credit.

Run `sh tools/v9/replay_templates.sh` for a fresh build with only
the verification examples. To rebuild the sample after the discovery
executables are available, use an empty directory for the paired
outputs. Keep the [binding record](proof_binding.json) unchanged.

    pairs=$(mktemp -d)
    GENESIS_REPLAY_PAIRS="$pairs" python3 -I tools/v9/inventory.py
    python3 -I tools/v9/proof_binding.py --input "$pairs"
    python3 -I tools/v9/template_bundle.py --export "$pairs"

## Study 445. Test independence at the learned step

The [catalog overlap review](INDEPENDENCE.md#study-197-check-the-logarithmic-primitive)
links all 154 rows if a learner can use endpoint primitives.
The [finite operations](evaluation/methods/RESULTS.md) have ten
different definitions. A single rank calculation predicted every
sampling cost in 640 trials. The [witness ordering study](evaluation/witness/RESULTS.md)
has ten groups by proof after two mergers. Four feedback types
remain in its sensitivity review. It measures search order.

The star edits could also give a misleading split. The ten sizes
of the timing test use one matrix update. Three-block and seven-block
inputs use the same loss test. Both fit the same proof search.
All the cases are public now. Keep them together for learning.

The next test should give each group its own source, mathematical
operation and proof. Record a result only after independent replay.
Expose the same allowed learning interface in each group. Check
whether shared mathematics predicts the decisions before counting
the groups. No existing public record becomes a fresh test.

The code review also found a gap. The general journal accepts
formula, equality, optimum and continued fraction evidence. The
star run currently keeps its accepted records in separate files.
Before freezing more tasks, add the positive and negative results
to the journal and test source binding, restart and corruption.

## Study 519. Audit three more proof operations

The [additional reader](local_audit.py) checks four prefix covers,
six separation proofs and 18 finite cut limits. It rejects a missing
prefix, an invalid modulus and a zero upper certificate in each case.
Prefix coverage enumerates every failed interval. The residue proof
instead uses bounds on the three moments and an exact gap test.
The cut operation needs both a local proof and an edge obstruction.

The current total is 34 reviewed operations across 46 interfaces.
The two earlier mergers give 32. If one also groups cut limits with
the general bound and attainment method, 31 remain. The count is a
review of proof methods. It says nothing about which methods the
engine can learn without help.
