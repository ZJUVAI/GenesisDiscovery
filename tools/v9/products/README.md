# How many terms determine a product system?

For the system below, **four observations usually suffice**. Two exact
parameter conditions delay recovery to the fifth or sixth observation.
The [Rust checker](../../../crates/verify/src/observation_tree.rs) verifies
the full partition. The method has a published precedent. Priority for
this particular application is unknown.

## Statement

Choose real x, c and d with c and d both nonzero. The observer knows
these parameters. For n>=0 define

```text
a(n) = 1 + 2n + (n−1)x
A(n) = [[a(n), −n−1], [1, 0]]
B    = [[c, d], [1, 0]]
X(n+1) = (A(n) ⊗ B) X(n).
```

The tensor product replaces each entry of A by that entry times B.
The [input file](system.json) gives the resulting four by four matrix.
The initial column X(0) is arbitrary. At each step we see only its
evolving first coordinate. The table gives the minimum number of
consecutive observations from index zero that determine the initial
column and all later observations.

| Condition | Minimum | Example (x,c,d) |
|---|---:|---|
| c² + d(x+5) ≠ 0 | 4 | (0,1,1) |
| c² + d(x+5) = 0 and 2x+3 ≠ 0 | 5 | (−6,1,1) |
| x = −3/2 and d = −2c²/7 | 6 | (−3/2,1,−2/7) |

The last line is equivalent to both tests vanishing. This statement
uses all four-dimensional initial columns. Restricting the column to
a single tensor product would change the question.

## Proof

Let R(j) be the row that gives observation j from X(0). Thus R(0)
is the first coordinate row. For j>0 multiply that row on the right by
the transitions at indices j−1 down to 0, in that order. Put D(j)
equal to the determinant with rows R(0), R(1), R(2), R(j).

The [search](../../../crates/discover/src/generalize/pivots.rs) expands
each determinant. It divides by the preceding branch tests and removes
only factors known to be nonzero. The [certificate](proof.json) gives
the exact quotients. It implies the following three identities.

```text
D(3) = 6 d³ (c² + d(x+5)).
D(4) = 6 c d⁴ (2x+3)                 when D(3) = 0.
D(5) = −3 d⁵                         when D(3) = D(4) = 0.
```

The checker constructs the observation rows backward and expands the
determinants by minors. It checks each full polynomial identity,
including the quotients of the earlier tests. The last determinant
cannot vanish on its branch. Hence the first three rows are independent
in every case. Each zero determinant means the extra observation is
in their span. The first nonzero determinant gives four independent
rows and determines the initial column. Before that step a nonzero
column in the common nullspace gives the same observations as the
zero column and a different next observation. This proves minimality.

## Literature check

The search covered the parameter expressions, tensor products of two
recurrences, time-varying observability, rank loss in row-wise tensor
products and the projective cross-ratio. We also checked the equivalent
exceptional ratio d/c²=−2/7. This was a targeted search of public
sources. It did not cover every database or every change of variables.

- Connelly, Agarwal, Ergur and Thomas, [The Geometry of Rank Drop in a
  Class of Face-Splitting Matrix Products](https://arxiv.org/pdf/2301.09826#page=8),
  Theorem 4.1, equation (20). The preprint appeared in 2023 and was
  revised in 2024. Each R(j) here is the tensor product of two rows
  of length two. Both transitions are invertible on our domain.
  Their four-row rank criterion therefore applies to each D(j).
  Substituting our rows and simplifying gives a route to the table.
  The underlying determinant criterion is known.
- Doostmohammadian and Khan, [Minimal Sufficient Conditions for Structural
  Observability/Controllability of Composite Networks via Kronecker
  Product](https://arxiv.org/abs/1912.03470), 2019. Their structural
  analysis concerns generic parameter choices. Our calculation keeps
  the exceptional choices and specifies the first sufficient time.

We did not locate the displayed three cases together in these sources.
Treat this as a worked application of a known rank criterion. It has
no independent novelty credit.

## Replay

```sh
cargo build --offline --release -p discover --bin pivots -p verify --example pivot_replay
target/release/pivots <tools/v9/products/system.json >results/v9/product-tree.json
cmp results/v9/product-tree.json tools/v9/products/proof.json
target/release/examples/pivot_replay tools/v9/products/system.json tools/v9/products/proof.json
python3 tools/v9/products/check.py tools/v9/products/proof.json
```

The last command checks 39 exact rational examples by direct forward
simulation and rejects eight changes to the input or proof. Only the
polynomial check establishes the full parameter result.

## Reverse generation from a rank failure

The previous system needs at most six observations. Can the required
number grow without a fixed limit in dimension four? Yes, if the
transition can depend on a known input that stays zero for a long time.

Let B be the matrix above. Fix nonzero real c and d. Let h be a known
sequence of real inputs. At step n, use the transition
(B + h(n) P) ⊗ B. Observe coordinate zero, starting at time zero.
Suppose the first nonzero input occurs at N ≥ 2. All later inputs are free.

| P | Minimum observation count | First visible change per unit input |
|---|---:|---:|
| [[1,0],[0,0]] | N+2 | −d |
| [[0,1],[0,0]] | N+2 | c |
| [[0,0],[1,0]] | N+3 | −cd² |
| [[0,0],[c,d]] | N+3 | d³ |

The last column uses the hidden direction at step N. If h stays zero,
no finite prefix determines the initial column. This claim concerns the
initial column. Two different columns can still give the same outputs.

The [generator](../../../crates/discover/src/generalize/reverse_state.rs)
checks the earlier proof. It finds a constant matrix block B and checks
that every block is a polynomial multiple of B. It then sets both
factors equal. It solves linear equations for a constant direction
invisible in the first three outputs. Finally it changes one entry at a
time. If that fails, it tries adding a multiple of a row of B. The
choice of search operations was manual. Swapping factors just exchanges
coordinates 1 and 2. The search skips that copy.

### Why the count is exact

With zero input the first three observation rows have minor −cd⁴ in
columns 0, 2, 3. Their common null space therefore has dimension one.
The vector v = (0,−1,1,0) spans it. The zero-input matrix sends v to
−d v at every step. Thus the difference between two indistinguishable
states persists until N and has zero first coordinate.

Apply the transition at N to v. In the first two cases the first
coordinate equals h(N) times the table entry. In the last two cases
it is zero. One more transition gives h(N) times the table entry,
independent of h(N+1). All four entries are nonzero. This removes the
only remaining ambiguity. Counting the observation at time zero gives
the stated minima. For example, N = 32 requires 34 or 35 observations.

The [checker](../../../crates/verify/src/delay.rs) replays the minor,
invariance and release identities with exact polynomials. It uses a fresh
symbol for the next input. It accepts only nonzero constant multiples
of products of factors known to be nonzero for the required nonvanishing
tests. The [four certificates](delays.json) use one construction.

The first attempt at the last row changed only the lower right entry.
The factor d(c²+d) can vanish. For c = 1, d = −1, N = 2 and a single
unit input, five observations fail. Adding the first row of B to the
second row with scale h(n) removes this exception. This changes the
system. The next section resolves the original exceptional branch.

Run these commands from the repository root.

```sh
cargo build --release -p discover --bin reverse_state -p verify --example delay_replay
python tools/v9/products/delay.py
```

The audit regenerates the saved bundle in an isolated process and
checks each result in a separate verifier. It compares exact matrix
ranks for 240 cases. It also tests the failed perturbation and rejects
damaged evidence. The construction does not establish priority or a
bound for a fixed class of low-degree polynomial transitions.

## When a later input destroys information

For the [original lower-right change](original.json), use P = [[0,0],[0,1]].
Write h, u, v, w for the inputs at N through N+3. Here h is nonzero.
Read this table from the top. Take the first row that applies.

| Test | Minimum number of observations |
|---|---:|
| c²+d ≠ 0 | N+3 |
| c+u ≠ 0 | N+4 |
| (c+h)(c+v) ≠ 0 | N+5 |
| All three tests vanish | Recovery is impossible |

The [search](../../../crates/discover/src/generalize/release.rs) starts
with the matrix alone. It finds the hidden direction and follows it
through successive inputs. The [checker](../../../crates/verify/src/delay.rs)
checks the initial minor and the action of the zero-input matrix.
It checks each step again from the matrix and the [certificate](trace.json).

At N, scale the hidden difference to (0,−1,1,0). The next observation
difference is zero. The second difference is dh(c²+d). If it vanishes,
use d = −c². The third difference then equals c⁵h(c+u). If it also
vanishes, use u = −c. The next **full state difference** is

```text
−(c+h)(c+v) (c⁷, c⁶, −c⁵w, −c⁴w).
```

Its first coordinate is nonzero exactly when the third test passes.
Otherwise the two states coincide. All future transitions preserve equality.
This last check is essential. A long list of zero outputs alone would
leave open the possibility of later recovery.

For c = 1, d = −1 and N = 2, the inputs (1,0,0) require six observations.
Inputs (1,−1,0) require seven. Inputs (1,−1,−1) prevent recovery forever.
Inputs before N are zero in each case.

```sh
cargo build --release -p discover --bin release_trace -p verify --example trace_replay
python tools/v9/products/check_trace.py
```

The direct rank audit checks 432 cases. The new search also handles the
four earlier examples. The proof covers all real inputs in the stated
domain. The implementation searches at most five steps after release.
