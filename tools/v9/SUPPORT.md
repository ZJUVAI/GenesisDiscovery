# Transfer the terms of a proof

## Public protocol

A state law relates three consecutive observations of a two-variable
system. Its coefficients are polynomials in time n and parameter x.
The baseline uses the 16 terms n^i x^j for 0 ≤ i,j ≤ 3. One sample
gives three values. The verifier checks the resulting law for every
parameter and every step.

Use both previous pilot state proofs. For each term with nonzero
coefficient include all terms with smaller or equal powers in both
variables. Take the union across all three coefficients and both
parents. This is a guess about which terms will be useful. Check
the parents before making it. No target value enters the guess.

Use the same Lines order as the pilot. With the other coefficients
set to zero, try a proof once the remaining fit is unique. On failure
keep the observations and continue to full rank. Compare with the
same number of initial terms in the original order, with a proof
attempt at the same rank using the original free variables, and with
full rank alone. Include the earlier each-rank search as a control.

Use the 18 public state systems from the rank study. Compare successes
at six samples and within 36. Check the bound of six before seeing
new results. Count every sampled point. Include parent replay in
timings. Check all conclusions against their original systems. Do
not credit these public cases as independent groups.

## Result

The parents selected 1, x, n, nx, n² and n²x. The six observations
at the start of Lines have full rank for these terms. Order the
monomials by time degree first and parameter degree second. With this
order, the first six terms alone fail on all 18 inputs at six samples.

| Method | Proved at six | Proved within 36 | Total observations | Median CPU ms |
|---|---:|---:|---:|---:|
| Full rank | 0 | 18 | 288 | 67.17 |
| Each rank | 0 | 18 | 210 | 48.45 |
| Try rank six and full rank | 0 | 18 | 288 | 109.23 |
| First six terms | 0 | 18 | 288 | 99.15 |
| Terms from checked parents | 12 | 18 | 168 | 89.52 |

The two simpler systems for each k took six samples. Each dense system
failed at six and passed at 16. The original observations remained
available for the larger fit. Every successful proof matched full rank.
Times cover five rotations with Rust replay. The last three methods
also reload the pilot file and check both parent proofs. The two term
methods check those parents again within Rust. Input generation and
the separate audit of test traces are outside these times. Checking
each rank was fastest on this batch.

[Proofs and costs](sample_support.json) can be checked with
`python3 -I tools/v9/replay_support.py`. Run
`python3 tools/v9/sample_support.py` to regenerate them.

## Generate inputs from the six terms

Write the two current state entries as u and v. The next entries
are Au+Bv and Cu+Dv. Each of A, B, C and D is a linear combination
of 1, n, x and nx with four independent scalar coefficients. A pattern
specifies which of the 16 coefficients may vary. All other coefficients
are zero. A free coefficient may also be zero. Require at least one
free coefficient in B. This leaves 15 × 4096 = 61,440 patterns.

Write A′ and B′ for A and B at time n+1. Use u₀, u₁ and u₂ for three
successive first entries. The signed minors give the identity

    (AD−BC) B′ u₀ − (A′B + B′D) u₁ + B u₂ = 0.

This follows by substituting u₁ = Au+Bv and u₂ = A′u₁+B′(Cu+Dv).
There is no division by B. At a zero of B the relation can lose order.

**Question.** For which patterns do all three coefficients always use
only 1, x, n, nx, n² and n²x? This concerns the signed minors as
written. Another recurrence or division by a common factor can change
which terms occur.

**Reverse search.** Rust multiplies symbolic transition matrices.
It expands the three minors using exact polynomials. For each term
outside the six, record which input variables occur in its coefficient
monomials. Remove supersets of smaller forbidden sets. Enumerate the
remaining patterns. A maximal pattern permits no additional variable
without losing the guarantee. The [separate enumeration](replay_patterns.py)
uses the displayed identity. Shifting n by one can only lower its degree.
The allowed set includes every lower power. In each coefficient the
highest powers of each product cannot cancel across different input
monomials. The two products of opposite sign have different variables.

**Concrete check.** Assign the j-th scalar the value 2j+1 when active,
starting at j=0. Order entries as A, B, C, D and powers as 1, n, x, nx.
All nine maximal examples passed at six observations. All 67 distinct
extensions by one variable failed at six and passed at 16. The
[records](sample_patterns.json) include the attempts and proofs.
These tests alone cannot settle the question for all scalar values.

## Check all coefficient values

The [symbolic proofs](state_families.json) use the existing L0 polynomial
identity rule. The verifier builds the expected expressions directly
from the pattern. It checks all three coefficients and their combined
identity on arbitrary state entries. It also checks the allowed powers.
The nine maximal patterns give nine specializations of one construction.

For each of 30 minimal forbidden sets, check the entire symbolic identity
and a nonzero polynomial term outside the six. A concrete example for
each set also passes recurrence replay. The independent reader checks
the actual signed minors on a four by four grid. This determines each
polynomial because the degree is at most three in each variable.
A scalar multiple of a recurrence could have different powers. Checking
the minors excludes that ambiguity.

Every subset of a maximal pattern inherits its guarantee by setting
variables to zero. Every superset of a forbidden set inherits a failing
example by the same operation. The reader checks that these two tests
partition all 61,440 eligible patterns without overlap or gaps.

| Result | Patterns |
|---|---:|
| The six terms always suffice | 2,488 |
| At least one coefficient choice needs another term | 58,952 |

These counts classify patterns. They give no count of independent
theorems. No literature review or priority claim is attached.

## Replay the reverse search

```sh
cargo build --offline --release -p discover --bin v9 -p verify --example v8_replay
python3 -I tools/v9/replay_support.py
python3 -I tools/v9/replay_patterns.py
python3 -I tools/v9/replay_state_families.py
python3 tools/v9/test_sampling.py
```

Use `sample_patterns.py` and `sample_state_families.py` in this directory
to regenerate the two records from the pilot proofs. The replay scripts
use the verifier alone. The mutation tests also exercise discovery.

## Reuse the symbolic proofs

Use one concrete system for each of the 2,488 covered patterns.
Set each permitted scalar to the same odd integer as in the boundary
test. All methods must return identical signed minors. Rust checks
each law against its own system. An independent grid check binds it
to the signed minors. The [compressed record](substitution.json.gz)
contains every concrete law, the selected parent, the unrestricted
law and the timings.

| Method | Median CPU ms for 2,488 cases |
|---|---:|
| Fit all 16 terms for each case | 7349.711 |
| Use one unrestricted symbolic proof | 467.325 |
| Use the first matching proof among nine | 336.673 |

The engine compiles the symbolic polynomials into products of input
coefficients. It then substitutes each concrete input. The clock
includes input construction, parent proof replay for substitution,
compilation, search and independent replay of all outputs. It excludes
the earlier discovery of the parent proofs, selection of the common
input list and the separate grid audit. Three rotations gave a 21.83×
ratio between fresh fitting and the nine proofs. This measures the
benefit of substitution for these inputs. The unrestricted proof alone
already gave 15.73×. A comparison with one proof is necessary to
isolate any benefit from learning which terms to use.

Run `python3 -I tools/v9/replay_substitution.py` to check the record.
Run `python3 tools/v9/sample_substitution.py` to replace it.

## Skip zero products

Store the required input positions for each monomial. If a required
coefficient is zero, skip that product. Compare both libraries with
and without this check in eight rotations. Replay all 2,488 results
each time. The concrete proofs and parent choices must be unchanged.

| Library | Products before | Products after | Before, median ms | After, median ms | Faster runs |
|---|---:|---:|---:|---:|---:|
| One general proof | 537,408 | 25,437 | 351.28 | 363.34 | 5/8 |
| Nine restricted proofs | 66,748 | 25,437 | 328.32 | 326.40 | 4/8 |

The operation count fell sharply. The end-to-end time showed no clear
gain from skipping zeros. The gap between the libraries was also
smaller in these runs. Use the general proof when a pattern falls
outside the restricted library. The six-term result remains useful
when the number of observations is limited.

Run `python3 -I tools/v9/replay_skip.py` to replay the source laws,
count products and summarize the [eight rotations](sample_skip_cost.json).
Run `python3 tools/v9/sample_skip.py` to repeat the timed comparison.
