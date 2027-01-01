# Recover a polynomial from two directions

## Study 203. Generate an ambiguity and prove recovery

Write V for the rational polynomials in p,q of total degree at most d.
Let N = (d+1)(d+2)/2. Give the learner a nonzero value at (1,1).
A query returns the pair of values at x and x+s up to a common nonzero
factor. Two zero values give a separate response. Use s = (1,1)
and s = (1,0). The measurement includes a zero at either end.

### Why one direction fails

For every nonzero polynomial f the different polynomial

    g(p,q) = f(p,q) (1 + c (p−q)²),   c > 0

has the same anchor and all the same diagonal responses. The extra
factor is positive and unchanged by simultaneous translation. The
[converter](../../../../crates/discover/src/generalize/ratio_fit.rs)
multiplies coefficients directly. The [checker](../../../../crates/verify/src/relative.rs)
checks the polynomial identity on a rectangular grid with more distinct
nodes in each variable than the degree. This also certifies the zeros.

### A bound for all degrees

For every d ≥ 1, at most N−1 adaptive queries on {1,...,2d}² suffice
to recover any f in V with the stated anchor. The bound counts pairs,
excluding the anchor. The second point can lie just outside the grid.

Keep the linear space compatible with all homogeneous constraints.
It contains the true polynomial. If its dimension exceeds one, choose
independent polynomials A and B in it. For either direction form

    W(x) = A(x) B(x+s) − B(x) A(x+s).

Its degree is at most 2d−1 since the leading terms cancel. If both
directions gave zero throughout the grid, both W would vanish
identically by polynomial interpolation. Then A/B would be a rational
function invariant under both translations. In the horizontal direction
regard it as a rational function of p over the field of rational functions
of q. A finite pole would have infinitely many integer translates.
With no finite poles it is a polynomial. A positive degree polynomial
cannot have period one by its leading difference. Thus A/B depends only
on q. The diagonal direction then makes it constant by the same argument.
This contradicts independence.

At a point with W nonzero the two evaluations on the space have rank
two. A nonzero returned pair (u,v) gives one new equation
v f(x) − u f(x+s) = 0. A double zero gives two new equations. Each query
therefore removes at least one dimension. At dimension one use the
anchor to fix the scale. For a constant nonzero true polynomial every
query gives just one equation. With fewer than N−1 pairs a nonzero
perturbation remains after fixing the anchor. Scale it to avoid zeros
at the finitely many queried points. This gives the same transcript
and proves the worst-case lower bound.

This argument is a written proof. The Rust implementation covers
degrees one through five and bounded rational inputs. For each
transcript the verifier reconstructs all rows, checks the candidate
and proves full rank with the anchor. It checks the original values
through the [driver](directions.py) and the earlier symbolic certificates.
The general proof is separate from individual replay.

### Result and limits

Take all 11 quadratic and nine cubic answers from study 199.
Use c = 1 and supply the increased degree bound. The search sees only
the degree, scale and answers to its requested probes. Diagonal probes
come first. The [saved records](directions.json.gz) contain 20 verified
ambiguities and 20 unique recoveries. The degree-four cases used 14
probes each. The degree-five cases used 20 each. Each used exactly
two horizontal probes. These are related controls. A linear control
also passed. A Rust test checks two simultaneous zeros. Six damaged
certificates failed. The two extra probes observed here do not by
themselves give a formula for the number needed by other inputs.

### Related work

We searched for shift quotients, compatible rational functions, adaptive
polynomial interpolation and reconstruction from relative measurements.
[Chen, Feng, Fu and Li (2013)](https://arxiv.org/abs/1301.5046)
study compatible rational functions for systems of shift and other
operators. [Chen and Ng (2021)](https://arxiv.org/abs/2109.04365)
give rank criteria for recovery from complex phase measurements.
The measurement models differ. This initial check does not settle
priority for the grid, directions or bound. No novelty claim.

### Replay

```sh
cargo build --offline --release -p discover --bin directions -p verify --example v8_replay --example family_replay -j 8
python3 -I tools/v9/evaluation/methods/directions.py
```

Add `--generate` to repeat generation and recovery.

## Study 204. How many probe rows span the grid?

For a fixed start and direction, list the values of W for every pair
of different monomials in V, once per unordered pair in a fixed order.
Call this list a row. By expansion, every W(A,B) at this probe is a
linear combination of the entries. The coefficients depend only on A,B.
Thus a set of rows that spans the grid suffices at every search step.

The [search](../../../../crates/discover/src/generalize/ratio_fit/grid.rs)
kept each independent row in turn. It tried diagonal probes first.
Within each direction it sorted by p+q and then p. Degrees 1, 2 and 3
gave ranks 3, 15 and 35. The fitted polynomial 4d²−1 predicted 63 and
99 at degrees 4 and 5. Both matched. The [verifier](../../../../crates/verify/src/relative/grid.rs)
used a separate elimination algorithm to check independence and full
span for [all five grids](direction_grid.json). It rejected a missing
row, a duplicate, a point outside the grid and a distinct dependent row.

### Written proof for every d ≥ 1

Put L = 2d−1. Keep positive integer starts in these two triangles.

- For the diagonal use p+q ≤ L+2. Omit (L+1,1).
- For the horizontal use p+q ≤ L+1.

The degree L part of W for a step (a,b) is aU+bV. Here U and V are
the two entries of A_d grad B_d − B_d grad A_d. The subscript d
selects terms of degree d. This follows by expanding the shift.
Euler's identity gives pU+qV = 0, so (U,V) = (qH,−pH) for some
homogeneous H of degree L−1. This holds for any linear combination
of the paired polynomials too.

Suppose both components vanish on their selected starts. Values on
the full first triangle determine a polynomial of degree at most L.
Indeed the first row has L+1 points, so a polynomial zero there has
factor q−1. Divide and repeat on successive rows. With one point
omitted the diagonal polynomial can only be a multiple of
(p−1)(p−2)…(p−L). Its leading part must vanish at (1,1) because it
equals (q−p)H. Thus the multiple is zero and H is zero. The horizontal
polynomial now has degree at most L−1. The second triangle determines
it by the same argument. This proves that the selected rows span.

To prove independence, replace the two components by the horizontal
one and the diagonal minus the horizontal one. For monomials with
exponents (i,j) and (m−i,n−j), the terms of degree k = m+n−1 are

    ((m−2i) p^(m−1) q^n, (n−2j) p^m q^(n−1)).

Omit terms with a negative exponent. Different (m,n) use disjoint
positions. Put t = m+n. For 1 ≤ t < 2d we can choose i+j equal to
r = max(0,t−d) or r+1. Both monomials then have degree at most d.
If m is positive, fill r places using capacities (m−1,n). Increase
i by one to get a second choice. The difference in coefficient vectors
is (−2,0). The same argument works for n positive. Thus all 2(k+1)
positions are available at degree k. At t = 2d only i+j = d is possible.
The vectors sum to zero across the two entries. For m,n positive,
fill d−1 places with capacities (m−1,n−1). Add one to either entry.
The difference gives a nonzero multiple of (1,−1). The boundary
cases give zero. This makes L independent leading terms at the top.

Independence of the leading parts at each degree gives independence
across degrees by taking the highest degree first. The grid determines
these polynomials. Its rank is therefore at least L(L+1)+L = 4d²−1.
This equals the size of the two triangles. This proves the minimum
for linear span. A smaller set might suffice to distinguish individual
polynomials. Priority is open. Replay with the binaries above and
`python3 -I tools/v9/evaluation/methods/grid.py`. Add `--generate`
to repeat the search and fit.

## Study 205. Use the checked grid in one pass

A pair of evaluations that is dependent on the current space stays
dependent on each subspace. After an answer, the pair just queried
is also dependent on the new space. Thus the scanner can continue
from the next point. A discarded row in study 204 is a combination
of earlier rows. When the scan reaches it, all those rows give zero
on every pair in the current space. Removing this row preserves the
query sequence. These arguments include the case of two zeros.

The [scanner](../../../../crates/discover/src/bin/directions.rs) checked
each supplied basis before use. The three runs gave identical
[transcripts](scan.json.gz), including values, points and final answers.
The independent checker replayed every recovery. The counts below
follow from the positions in the two ordered lists. A restart costs
the sum of the positions. One pass costs the last position. The
search stops at dimension one without checking any further points.

| Inputs | Full grid with restart | Full grid once | Basis once | Queries in each run |
|---|---:|---:|---:|---:|
| 20 related polynomials | 5,665 | 1,644 | 911 | 334 |
| Linear control | 6 | 5 | 3 | 2 |

These counts exclude basis preparation and verification. They measure
point tests, not elapsed time. They do not establish transfer to new
families. Use `python3 -I tools/v9/evaluation/methods/scan.py --generate`
after the build above. Omit the flag to replay the shared transcript.

## Study 206. Visit connected points first

Start at the known value (1,1). Visit points in the order they were
reached. For each point follow each outgoing edge of the checked grid
to a new point. Stop after reaching N points. The [builder](../../../../crates/discover/src/generalize/ratio_fit/grid.rs)
checks the constant polynomial with response (1,1) on every edge.
Uniqueness for this constant implies that the N evaluations are
independent. Any nonzero polynomial vanishing at all N points could
otherwise be added to the constant without changing the data.

For the grids in study 204 the nodes are (1+i+j,1+j) with i,j ≥ 0
and i+j ≤ d. Both outgoing edges exist at every earlier layer.
This is an invertible change of variables on a triangle. The proof
of interpolation in study 204 applies. As long as each parent value
is nonzero, the response fixes the next value. Every tree edge then
gives an independent equation. A zero at a leaf does no harm.

The [20 examples](tree.json.gz) took 334 point tests and 334 queries.
None needed another point. The number of horizontal queries increased
from 40 to 245. The order trades directions freely. The linear control
used two tests. For each degree bound d from 2 to 5 and each integer
k from 2 to d we also tried p−k, q−k and (p−k)(p−k−1).
All [30 controls](blocked.json.gz) required the remaining grid.
The scanner tested 920 points, queried 428 and saw seven double
zeros. All passed exact replay. These are repeated stress tests
at different bounds. Use `python3 -I tools/v9/evaluation/methods/tree.py`
with `--generate` for search or without it for replay.

## Study 207. Interpolate directly along the tree

Use coordinates p−q, q−1, d+1−p. On the tree these are all triples
of nonnegative integers that sum to d. For a triple (i,j,k) use

    binom(p−q,i) binom(q−1,j) binom(d+1−p,k).

Here binom(z,i) is the product of z−r for 0 ≤ r < i divided by i!.
At the matching node the product is one. At each other node a
coordinate is too small, so the product is zero. Rust tested the
full evaluation matrix for d from 1 to 5.

The [direct method](../../../../crates/discover/src/generalize/ratio_fit/interpolate.rs)
uses each ratio to compute the next value. At a blocked edge it builds
a basis for the remaining space. One polynomial interpolates the known
values with zeros elsewhere. Each unused node contributes its own
basis polynomial. Their span permits any common scale and any unknown
values. Thus ordinary search can resume at that same edge.

The [timing driver](direct.py) supplied a saved answer only after the
same question arrived. It required identical output. Each child checked
the grid, the tree and the final proof with the independent verifier.
CPU includes process startup and table setup. It excludes the parent
driver and its extra audit of the original functions. The [four paired
runs](direct.json) alternated method order. Median CPU in milliseconds
fell from 1,359.84 to 1,031.29 on 20 examples. On the 30 controls it
fell from 1,211.51 to 1,141.13. One control run was slower. These
measurements include the original full integer grid elimination.
Use `python3 -I tools/v9/evaluation/methods/direct.py` to read the
record. The flag `--generate` measures the current binaries.

## Study 208. Reduce the cost of exact verification

The [grid verifier](../../../../crates/verify/src/relative/grid.rs)
now uses products of binomial polynomials in p−1 and q−1. The leading
monomials have distinct exponents with nonzero coefficients. This
change of basis is invertible. Each old determinant is a linear
combination of new determinants by expansion, and conversely.

The verifier works on columns of the evaluation matrix. At each
proposed row it needs a column with a nonzero entry. Use this pivot
to clear the row from all other columns. Divide each remaining column
by its common positive integer factor. Remove the pivot column and
the row. This reduces rank by exactly one. After the last proposed
row all remaining entries must vanish. This also checks omitted rows.
If any intermediate product, difference or absolute value exceeds
the signed 128-bit range, start again with the original arbitrary
precision check. The initial binomial values and products are bounded
by the checked degree and grid limits.

The [new timing record](direct_columns.json) uses the protocol in
study 207 and the same 50 logs. With the new check the medians were
440.30 and 181.93 ms for the 20 examples, and 377.05 and 336.39 ms
for the 30 controls. The direct method lost one control run.
The new paired ratios are 2.42 and 1.12. The two studies ran at
different times. The difference between studies is descriptive.
The current driver writes the new file and preserves the old one.

Both grid algorithms also agreed in 95 Rust comparisons. These used
five complete bases and 90 changes to the order and proposed size.
