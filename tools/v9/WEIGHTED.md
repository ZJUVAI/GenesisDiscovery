# Transfer a recurrence through a weighted sum

## Public test design

Start with the nine maximal two-entry patterns from the
[reverse search](SUPPORT.md). Include the first nine distinct extensions
by one variable in increasing mask order. Use the same positive integer
coefficients as in that search. Fit each parent from scratch on a four
by four grid. Check the parent before use.

Add a first state y with y(n+1) = a(n,x)y(n) + b(n,x)u(n).
Here u is the previous first entry. Use these five pairs for every parent.

| a | b |
|---|---|
| 1 | 1 |
| n+1 | 1 |
| 1+x | n−1 |
| n+x | x−2 |
| 1+nx | n+x−nx |

Keep zero values of b in the grid. The first pair repeats the running
sum test. No division by b is permitted in a proof at such points.

Compare a full fit on 49 points, a fit using terms predicted from the
parent, and direct composition of the parent law. Also run the existing
adaptive state solver. Independently replay every result against the
complete three-entry system. Compare signed minors exactly for the first
three methods. Allow a different normalization for the adaptive solver.
Compare terms and samples separately from CPU. Include verification in
timing. Report parent generation and replay separately. Use four balanced
rotations. Count a failed prediction as a failure even if a later method
solves the case. All examples share one construction.

## Why the transfer works

Write c(j) for the polynomial coefficients of the earlier law. Its
order is r. Use subscripts for shifts of the time index. Multiply
the earlier identity by the product of b₀ through bᵣ. Each summand
then contains bⱼ uⱼ. Replace this factor with yⱼ₊₁ − aⱼ yⱼ. After
a sign change the new identity is

    sum over j of c(j) (aⱼ yⱼ − yⱼ₊₁) product over k ≠ j of bₖ = 0.

The calculation uses polynomial operations and holds even when a
factor vanishes. The leading coefficient can vanish at a point.
No forward prediction by division is required there.

With the earlier signed minors, this formula gives the new signed
minors. To see this, put the observation rows for y₀ through yᵣ₊₁
in a matrix. Subtract aⱼ times row j from row j+1 in descending
order. The first row is the first coordinate vector. The remaining
rows start with zero and contain bⱼ times the earlier observations.
The signed minors of this transformed matrix are zero followed by
the negative of each earlier signed minor times all the other b
factors. Undoing the row operation on the relation gives the formula
above. A row operation has determinant one, so no scale factor enters.

The prediction uses only powers present in the parent law and in a
and b. Add exponent pairs for r factors of b and for either a or 1.
Include all smaller powers in both variables. Shifting time can only
decrease its exponent. This predicts a grid with rows of decreasing
width. Take divided differences in time first. Fit each difference
as a polynomial in x. Convert from falling factorials to powers of n.
Every division by an integer must have zero remainder.

## Three-entry results

All four methods solved all 90 cases. The predicted fit and direct
composition returned the same signed minors as the full fit.
The [reader](replay_weighted.py) checks these minors independently
on the full grid. The Rust verifier checks the recurrence for all
initial vectors, time indices and parameter values.

| Method | Child samples | Median CPU ms |
|---|---:|---:|
| Full fit | 4,410 | 95.63 |
| Earlier adaptive solver | Unmeasured | 131.82 |
| Predicted terms | 1,705 | 66.90 |
| Direct composition | 0 | 49.55 |

The 18 parent fits required another 288 observations and a median
16.03 ms including replay. The two transfer times include checking
the supplied parents inside Rust. All times include external replay
of the results. They exclude common task preparation and the separate
grid audit. The predicted set had 1,705 terms across the cases. The
actual laws used 1,637. Cancellation or a missing lower power can
make the prediction larger than necessary.

Use the [saved record](weighted.json.gz) with
`python3 -I tools/v9/replay_weighted.py`. Run
`python3 tools/v9/sample_weighted.py` to replace the record.

## Test automatic recovery

Use all 18 previous bases. Add the five weight pairs in order. At
depth two use the next pair cyclically, then the pair after that at
depth three. Test all 270 targets together. Reverse the order of
depths so each longest chain comes before its prefixes. Shuffle hidden
coordinates with a fixed seed. Keep the observed coordinate first.
Pass only the matrices to Rust. Compare the full fit, recursive recovery
without sharing, and recursive recovery with a per-run proof cache.
Start each run with an empty cache. Check all recorded intermediate
proofs as well as final results. Require equal signed minors, including
the orientation of the hidden coordinates. Use three rotations.

All 270 shuffled targets passed. The first 90 have five entries,
the next 90 have four and the last 90 have three. The engine finds
a row that uses one hidden source. It moves that source into the
first hidden position and removes the observed row and column.
It repeats this step until it needs a fresh fit. Each swap changes
the sign of every signed minor. The engine restores that sign.

| Method | Base fits | Proof nodes checked | Median CPU ms |
|---|---:|---:|---:|
| Fit every target directly | 270 target fits | 270 | 1933.33 |
| Recover each chain separately | 270 | 810 | 795.79 |
| Share exact repeated systems | 18 | 430 | 642.63 |

Each method started with the same shuffled matrices. Timing includes
all parent discovery, graph checks for recovery, and independent replay.
The separate grid audit uses a determinant expansion by columns. It
checked every node of the shared graph outside the timed region. Both
graphs returned identical final laws to the fresh fit. The benefit
from sharing alone is about 1.24×. These chains are related examples.

Run `python3 -I tools/v9/replay_recovery.py` to audit the
[proof graph](recovery.json.gz). Run `python3 tools/v9/sample_recovery.py`
to repeat the experiment.

## Two hidden sources

Mix the two hidden entries in the three-entry systems. Keep the same
18 bases. For each weight pair use the source ratios (2,3), (−3,5)
and (4,−6). Make a fourth case with independent time and parameter
weights. Compare recovery from the matrix alone with the full fit.
Do not allow a change of coordinates to use a singular matrix.
Save the transformation and check it against the input. Use four
timing runs. Report fallback cases separately.

All 360 mixed systems passed replay. For 270 cases the two weights
had a constant ratio. Divide their integer direction by its common
factor. Complete that row to a two by two integer matrix T of
determinant one using the extended Euclidean algorithm. In the new
coordinates the observed row uses one source. The audit checks
T M = M′ T for every coefficient matrix, the determinant, and the
original output direction. All transformed matrices met the input
limits. A change that exceeds the limits must fall back to fitting.

For the remaining 90 cases the second weight was 1+n+x. There was no
fixed direction. All needed a full fit under this rule. Median CPU was
201.16 ms with recovery and fallback against 268.70 ms for full fitting.
The graph had 414 nodes including 54 distinct two-entry bases.
Run `python3 -I tools/v9/replay_mixing.py` to check the
[record](mixing.json.gz). Run `python3 tools/v9/sample_mixing.py`
to replace it.

## Variable observations

Retain the 360 inputs. Use a row of polynomials to represent the
observation at each time. Compare three methods with fresh fitting.
Expand the entire state transition directly, remove the observed state
and expand the hidden transition, and share hidden transitions across
targets in the last method. Require equality to all saved full fits
and independent recurrence replay. Measure four rotations with no
saved transitions at startup. Report the 90 misses separately.

Let Hⱼ be the product of hidden transitions from the starting step
through step j−1. Let hⱼ be the observation row at step j. The row
hⱼ Hⱼ maps the initial hidden state to yⱼ₊₁ − aⱼ yⱼ. Compute the
signed minors of these rows. Substitute the differences into their
relation. This works even if no common direction exists.

| Median CPU ms | Fresh fit | Full polynomial expansion | Hidden expansion | Shared hidden expansion |
|---|---:|---:|---:|---:|
| All 360 | 376.27 | 239.87 | 206.24 | 203.83 |
| 90 changing directions | 118.77 | 81.03 | 75.67 | 73.23 |

All three expansions gave exactly the saved full laws. In particular,
the engine eliminated the 90 earlier fallback fits. Sharing cut the
number of hidden transition builds to 18. It had little effect on time.
These [timings](variable_cost.json) include independent Rust replay.
Compare methods within the same run. Timing varied between runs.
Run `python3 tools/v9/sample_variable.py` to compare with the saved laws.
The [mixed case audit](replay_mixing.py) checks those laws separately.

## Find the shortest recurrence

Use systems of sizes two to five. For each size d and order k from
one through d, make the first k entries an upper triangular chain.
Use two sets of diagonal entries. Use x(n−j) in position j,j+1 of
the chain, with j starting at zero. The remaining entries can depend
on the chain. They cannot affect its output. Test both this system
and an integer change of coordinates that keeps the first observation.
The change can hide the zero columns from a structural search.
This gives 56 public inputs. Include the full-order cases as controls.

Compare full minors, the earlier adaptive solver and the shortest
law search. Check the order with a separate witness. The test concerns
a polynomial law that holds for all starting states and all time and
parameter values. A fixed parameter can have a shorter law.

The full and adaptive methods each found 16 laws. Both missed all
40 cases where the true order was smaller than the dimension. The
new search proved all 56 with orders one through five. Their counts
were 16, 16, 12, 8 and 4. The 28 changes of coordinates preserve
the underlying problems. These tests do not give 56 independent laws.

For each candidate order k, take the first k+1 observation rows.
Select k columns where the first k rows have a nonzero determinant
polynomial. Their signed minors give the only possible relation up to
a common scale. Check that relation against all columns using the
independent verifier. If it fails, try the next order.

The lower bound uses an integer point where the determinant is
nonzero. The verifier reconstructs the first k observations from
each specified initial basis vector and checks the determinant by
the L0 polynomial identity rule. A polynomial that is nonzero at one
point cannot be identically zero. Thus the k rows are independent
over the field of rational functions in n and x. A lower order law
would give a dependence. This argument concerns identities. It does
not guarantee forward prediction at a zero of the leading coefficient.

Each variable has degree at most k(k−1)/2 in this determinant.
A square grid from zero through this bound must contain a witness.
Forty of the 56 cases needed a point other than the origin.
Run `python3 -I tools/v9/replay_shortest.py` to check the
[proofs](shortest.json.gz). Run `python3 tools/v9/sample_shortest.py`
to regenerate them.

## Add an order proof to earlier laws

Use the 270 shuffled systems and their saved full fits. Compare
a fresh minimum order search with reuse of the saved laws. For reuse,
replay the law, then search for an integer point and columns giving
a nonzero determinant. Do not assume a recurrence is minimal because
it passed replay. Also test an intentionally longer valid law.
Run three pairs in both orders. Include reading the existing laws in
the reuse cost. Include independent replay of the two bounds in both
methods. Report the cost of generating the earlier proofs separately.

Both methods proved minimum order for all 270 inputs. Each returned
the original law. In 198 cases the determinant at the origin could
not establish the lower bound. A different point worked. A valid
two-step relation for a constant output failed the minimum test, as
the same output has a one-step law.

The fresh search took 1505.73 ms on median. Reusing the laws took
1371.77 ms. Both times include the full determinant expansion during
independent replay. The reuse method reads the earlier graph file.
Creating the saved full fits had taken 1933.33 ms. Reuse makes sense
when the laws already exist. It saved little time in this comparison.

Run `python3 -I tools/v9/replay_strengthen.py` to check the
[paired proofs](strengthen.json.gz). Run
`python3 tools/v9/sample_strengthen.py` to repeat the comparison.

## Skip exact zeros during replay

The checker builds each observation matrix from the original system
and the selected columns. When a reconstructed integer entry equals
zero, the corresponding determinant term vanishes. Skip that term
before constructing the expression for the L0 identity check. The
source of every skipped zero is the verifier's own calculation.

On 270 proofs, [six paired runs](cofactor_cost.json) reduced median
replay CPU from 850.85 to 239.60 ms. The shorter expansion won all
six pairs. Both checks reject changed determinants, invalid columns,
singular sample points and a false claim that a two-step law for a
constant output is minimal. The total covers both recurrence and
determinant replay. It excludes discovery.

Run `python3 tools/v9/sample_cofactors.py` to measure both checks.
Run `python3 tools/v9/test_weighted.py` for the rejection tests.
Build the command and the separate verifier before running these tests.

```sh
cargo build --offline --release -p discover --bin v9 -p verify --example v8_replay
```

With the shorter check, a [second end-to-end comparison](strengthen_pruned_cost.json)
took 911.74 ms for fresh search and 813.60 ms for reuse on median.
The driver checked equality to the earlier witnesses in every run.
Use `python3 tools/v9/sample_strengthen.py --pruned` to repeat this test.

All these cases are public development inputs. The order proof allows
exceptional parameter values. For example, fixing x to zero in the
triangular chains removes the links between entries. The output then
has a one-step law. The order for a free parameter can be larger.
The existing tests give no independent group or priority credit.
