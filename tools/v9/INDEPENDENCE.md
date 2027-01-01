# Which proof groups can we keep separate?

The [earlier count](README.md#audit-overlap-between-constructions)
kept all uses of each main method together. It also kept both proofs
of any one row together. The [extended audit](independence.py) adds
other proof paths and shared mathematical steps. Each row carries a
set of dependencies. When two rows have a common dependency, keep
them in one group. Apply this rule until no group changes.

| Dependencies included so far | Group sizes among 154 proved public rows |
|---|---|
| Main methods and shared rows in the bundle | 126, 13, 7, 5, 2, 1 |
| Add the [eight other proofs](PAIR_TRANSFER.md) | 139, 7, 5, 2, 1 |
| Include a proof used inside another proof | 144, 7, 2, 1 |
| Keep common dilogarithm rules together | 145, 7, 2 |
| Also keep the angle calculation together | 152, 2 |

Row 134 connects moments to two-index cancellation in study 165.
Rows 32 and 42 connect harmonic sums to two-index cancellation.
The [odd-square branch](../../crates/verify/src/series.rs) of the
binomial prefix proof uses the integral square proof for rows 48 and 49.
Row 133 uses reflection and the Landen identity. Rows 146 and 151
[reuse these rules](HARMONIC.md#transfer-from-a-different-proof).
Only nonzero coefficients contribute a rule.

The last line applies a stricter test. The checker uses the same
principal angle argument in the moment, ladder, integral square and
harmonic angle proofs. Sharing an endpoint calculation can matter
when a policy learns which endpoint to try. For other tests the
preceding line can be more useful. The two rows that remain separate
are 96 and 114. They use one [binomial substitution](BINOMIAL_LOG.md).
These counts bound the number of splits under the stated rules.
They do not prove that the remaining groups are independent.

## Other available generators

| Generator | Main operation and reason to keep cases together |
|---|---|
| [First transfer diagnostic](evaluation/freeze.py) | A beta moment with different powers. Its ten labels belong with the moment proofs. |
| [Affine systems](evaluation/systems/freeze.py) | Eliminate the hidden state by signed minors. Dimension and determinant degree distinguish examples within one method. The existing test is already open. |
| [Observation windows](products/WINDOW.md) | Use ranks of observed states. Keep with the state systems for a conservative split because the same transition products supply both tasks. |
| [Optimum recovery](../discovery_families.py) | Quadratic completion and the sphere bound have different proof steps. Both experiments have public fitting and evaluation points. Keep the three quadratics together. |
| [Paired enumeration](../discovery_blind.py) | Changing the allowed variables can produce the same square identity. A domain label alone cannot establish a new group. |
| Continued fractions | The [checker](../../crates/verify/src/pcf/equality/mod.rs) transports results from a base proof. Classify by that proof before separating any groups. No sealed V7 inputs were inspected. |

The generator assessment is a source review. Only the catalog graph
is computed here. None of these public inputs qualifies as a fresh test.
For new cases, include the generating operation, equivalent statement,
base proof and learned parent dependencies before assigning groups.
A missing dependency can invalidate a split. The guard only checks
the declared dependencies. It cannot detect every mathematical equivalence.

## Reproduce

Build the replay example. Run `python3 -I tools/v9/independence.py`
to replay the evidence and compare every group with the
[saved report](independence.json). Use `--write` to update the report.
Run `python3 tools/v9/test_independence.py` to check transitive overlap,
missing cases and the earlier partitions against the stricter rule.
Run `python3 tools/v9/state_audit.py tools/v9/evaluation/systems/replay.json`
with the state replay example built to check the separate public diagnostic.

## Study 197. Check the logarithmic primitive

Adding the [tail groups](PRODUCT_GROUPS.md#study-191-bound-every-rational-correction-for-matched-products)
and then the binomial products leaves the last two groups at 152 and
two rows. The [extended check](endpoint_overlap.py) also looks for
a shared logarithm calculation across the two groups.

For the direct moment path, normalize the constant terms of the
numerator and denominator of the primitive to one. Require linear
polynomials 1+rt and 1−rt with opposite slopes. For the [binomial
path](BINOMIAL_LOG.md) require a nonzero contribution from atanh(r).
Recover r from the supplied argument y by (y−1)/(y+1).
The substitution x = rt gives twice atanh(x) as the same logarithm.
Require equality of r. Sharing the final constant alone is insufficient.

At r = 1/3 the two sides are rows 3, 75 and 126, and rows 96 and 114.
With this shared step all 154 rows lie in one [connected component](endpoint_overlap.json).
This strict split applies if proof selection can use the primitive.
It does not make the statements equivalent. No public row qualifies
as a fresh evaluation case.

Run `python3 -I tools/v9/endpoint_overlap.py` to replay the dependent
audits and compare the last partition. Use `--write` to refresh it.
