# Parameter families

## Study 456. Start with symbolic statements

Count a family once for a source construction with a free parameter
and a replayed law over a stated domain. A family can have several
proof methods. Different source constructions can use the same
proof. Keep changes of coefficients, orders, seeds, signs and
endpoints together. A list of finite successes alone earns no credit.

The [audit](family_audit.py) checks the following 38 candidates.
It tests the mathematical statements. Grouping still requires review.
This is a partial inventory. It gives no count of original discoveries
or independent evaluation groups.

| Identifier | Law checked by the verifier | Domain or limit |
|---|---|---|
| Area | Signed polygon area from an ordered boundary | Positive p and q |
| Sets | Total weight of independent vertex sets | Positive p and q |
| Path | Minimum path cost on an acyclic graph | Positive p and q |
| Operators | A coefficient after a product of differential operators | Positive p and q |
| Rotations | Weight of colorings up to rotation | Positive p and q |
| Jobs | Minimum total weighted completion time | Positive p and q |
| Distance | Squared distance to a fixed linear span | Positive p and q |
| Signs | Moment of a weighted sum of independent signs | Positive p and q |
| Maximum | Maximum of a polynomial on the unit interval | Positive p and q |
| Determinant | Signed determinant of a polynomial matrix | Positive p and q |
| chord | Two implications on four ordered points | [Positive points and nonnegative coefficients satisfying a quadratic equation](CHORD.md) |
| observations | Minimum observation length with exceptional parameters | [Real system parameter](OBSERVATIONS.md) |
| walk | Optimal simple path and cycle costs for a moving polygon | [A real cut from zero through four](POLYGON.md) |
| Factorial | Two-index factorial cancellation | [Polynomial identity after clearing factors](WZ.md) |
| Product | Two-index cancellation with a varying product | [Polynomial identity after clearing factors](WZ.md) |
| shifted_wz | Shifted reciprocal-power cancellation | [Positive real shift](SHIFTED_WZ.md) |
| diagonal | Cancellation with a moving lower limit | [Positive real shift](DIAGONAL.md) |
| dougall | Two recurrences for an alternating sum | [Cleared polynomial identities](DOUGALL.md) |
| moments | Signed updates of binomial powers | [All positive lengths and real weights for 466 identities](FINITE_SUM.md#study-475-reduce-the-scaled-rules) |
| sample_power | Coefficients of powers of reciprocal progressions | Integer powers ≥ 2 and indices ≥ 0 for the checked parent laws |
| harmonic_ode | Differential equation for a series of finite products | All formal coefficients and all values of the product parameter |
| log_series | Recover a rational logarithmic derivative from a periodic tail | All formal coefficients of each checked series |
| submodular | Extend local inequalities on set values to larger differences | Real values on the subsets of four elements |
| metric | Bound a direct edge cost by the cost of a route | Real costs on six vertices satisfying the triangle inequalities |
| convex | Bound a middle value by linear interpolation | Real sequences of length 16 with nondecreasing first differences |
| order | Propagate order on a square grid | Real values on a four by four grid that increase weakly along each edge |
| probe_error | Bound the separation of two points from two squared distances | [Real points on one side of the line through the probes](evaluation/independent/DIMENSION.md#study-500-error-in-two-squared-distances) |
| interval_variance | Bound variation by width or by distances to the endpoints | Real interval and 4, 6 or 8 entries |
| sorted_product | Compare matched and reversed products | Two ordered nonnegative real lists of length four |
| edge_product | Bound the sum of edge products by the squared total weight | Nonnegative real weights on complete graphs and cycles of sizes 3 through 8 |
| planar_distances | Cubic between six squared distances | Four planar points in the coordinates of study 534 |
| line_incidence | Relation between six minors | Four real columns of height two |
| binary_mixture | Moment determinant | Two real locations and one real weight |
| cubic_roots | Discriminant from root differences | Three real roots |
| complex_square | Squared norm after a quadratic map | Two or four real entries |
| bezier | Relations between unscaled cubic Bernstein terms | Real curve parameter |
| power_sums | Trace equations through the third power | Two real scalars or a real two by two matrix |
| spanning_tree | Tree weight from three weighted degrees | Triangle with real edge weights |

The five cancellation rows count only algebraic identities. Their convergence
arguments have separate documentation. The moving polygon row
covers costs on the verified intervals. The four-point row does
not count an induction on chain length.

### Duplicate checks and limits

The [finite operations](OPERATION_AUDIT.md) gave 40 symbolic answers.
All 1,560 exchanges of different answers failed. For a second check
ignore additive constants and coefficient signs. Pick three
noncollinear exponent pairs. Express each other exponent pair in
these coordinates with affine weights. Divide its coefficient by
the corresponding product of anchor coefficients. Clear the exponent
denominators before division. This cancels independent scaling of
the answer and both variables. Retain the smaller key under variable
exchange. All 40 keys still differ. These checks can miss general
changes of variables. Count only ten source operations.

The ten observation systems count once. Two proofs of the same
minimum do not add another family. The catalog reader checks all
original public bindings and all parent links. Only the five listed
constructions enter this audit. Further mergers are plausible.
Grouping area with determinants, both inverse binomial kernels
together and both shifted sums together gives 23 candidates.
The target of 50 remains open.

    sh tools/v9/replay_families.sh

## Study 475. One family for all signed moment updates

The 18 earlier rows remain unchanged. The additional row covers
466 normalized identities in seven powers. At each power, linear
combinations of the two-target rules with first order zero generate
all of them. The audit checks these statements and their ranks.
It counts one construction. The broader count is now 16.

## Study 476. Audit symbolic series and affine implications

[Three series checks](family_sources.py) each replay two earlier
examples with free parameters. Exchanging their witnesses fails
in both directions. The [power law](../../crates/verify/src/series.rs)
uses convolution of a fixed parent. The [product equation](../../crates/verify/src/harmonic/parameter.rs)
uses a parameter inside each finite product. The [periodic series](../../crates/verify/src/relative/log_series.rs)
starts from a prefix and a repeating block. The three sources have
different data even though differentiation appears in each proof.

The [affine witnesses](family_affine.json) prove 163 implications
about arbitrary real inputs. Their [sources](affine_transfer.py)
fix the finite sets of indices. The L0 checker rejected all 163
removals of a used term. The four groups differ in the structure
of the premises. Count no extra family for changing an index,
a route or a coefficient. The statements cover only the generated
targets. They do not claim arbitrary grid or sequence sizes.

The three earlier mergers give 23 candidates. A stricter test
counts all affine implications together and both power and product
equations together. This leaves 19. None of these counts is a
measure of independent transfer.

    cargo build --offline --release -p discover --bin affine_cone -p bench --bin bench -p verify --example affine_cone --example v8_replay
    python3 -I tools/v9/family_sources.py --search

## Study 500. One family for two error bounds

The two planar probes and the two points vary over the reals.
The [certificates](evaluation/independent/stability.py) cover
the closed half-plane and the region at a positive distance
from its edge. Count both together. The 160 integer cases add
nothing to this count. This gives 27 candidates. A stricter
review can group this argument with orthogonal projection.
With the earlier mergers this leaves 19.

## Study 519. Include symbolic bounds from the transfer test

The [additional audit](local_audit.py) checks all 19 bounds on
their original variables and all 19 equality points. It rejects
19 larger coefficients at the same points. The width and mean
bounds share the same variance. All edge sets use one objective.
The triangle occurs twice. Changes of multiplier, scaling,
signs and vector directions add nothing. The sorting comparison
uses one fixed list length and arbitrary real entries in its domain.

The total is 30 candidates. Combine sorting with the earlier
scheduling operation under exchange arguments. Combine interval
variance and edge products as quadratic bounds over nonnegative
data. With the earlier mergers this gives 20. The target is 50.

## Study 538. Group equations by the measured quantities

[Ten maps](IMPLICIT.md) produce 17 checked relations. Use eight
candidate source families. The trace and scalar equations agree
in both directions after a permutation. Combine the two length
identities under preservation of a norm. Count the four curve
equations together. The two-atom equation holds on that curve,
but the curve equations do not transfer back. Additional points,
column choices and midpoint substitutions add no candidates.

A broader count treats the distance, line, moment and tree
determinants as part of the existing determinant group. It joins
the scalar powers with the cubic discriminant under symmetric
polynomials. It leaves the norm and curve equations separate.
This adds three to the earlier 20. Thus 38 candidates reduce to
23 under the broader grouping. Neither total establishes
independent transfer. The original target remains 50.
