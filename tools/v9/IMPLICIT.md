# Equations between polynomial observations

## Study 534. Find relations without an answer template

The [input](evaluation/independent/implicit.py) lists polynomial
measurements and a maximum degree. For example, three real numbers
give their sum, sum of pair products, product and signed product
of differences. The [Rust search](../../crates/discover/src/bin/implicit.rs)
found the discriminant equation. It received no target equation.

Call the measurements y0, y1 and so on. Visit their products by
increasing total degree and then lexicographic order of the sorted
factor list. Keep the expansion in the original parameters and
the expression in the observations. Eliminate the last remaining
parameter monomial against the earlier rows. A zero row gives
an equation. Use its largest observation product as a replacement
rule. Every multiple of that product reduces to earlier products,
so the search can omit that branch.

[The reader](../../crates/verify/examples/implicit.rs) rejects
zero polynomials in observation space. It substitutes the original
measurements and verifies the resulting identity with L0 over all
real inputs. All [17 equations](evaluation/independent/implicit.json)
passed. All 34 changes failed. The ten public sources gave the
same equations and ranks with and without pruning. Expansions
fell from 427 to 369. Elimination steps fell from 649 to 432.
These are work counts. The rank comparison is a search diagnostic.

The six squared distances use four points (0,0), (a,0), (b,d),
(c,e). The six minors use four columns of a two-row matrix. Other
sources include the first four moments on two atoms, the cubic
discriminant, complex squaring, the four unscaled cubic Bernstein
terms, powers of two scalars, a quaternion rotation column, traces
of a two by two matrix and weighted trees on a triangle. The
scalar power sums and matrix traces agree after exchanging two
columns. Several identities are standard. These are public
engineering tests. They give no priority or transfer claim.

    cargo build --offline --release -p discover --bin implicit -p verify --example implicit
    python3 -I tools/v9/evaluation/independent/implicit.py --search

## Study 535. Match reordered observations

[Transport](../../crates/discover/src/bin/transport_law.rs) tries
one-to-one assignments. Three integer samples can eliminate a map.
Overflow skips that sample test. Every surviving law needs exact
substitution. Normalize the results by their first nonzero coefficient
and remove duplicate bundles. [Replay](evaluation/independent/transport_law.py)
checks both the original equations on reordered inputs and their
target forms. It accepted 56 checks and rejected 28 changes.

Of 44 ordered comparisons with equal observation counts, three
transferred. Matrix traces and scalar powers transfer in both
directions. The equation for two atoms also holds in two orders
of the cubic Bernstein terms. Consecutive terms in geometric
order have zero two by two minors. This forces the moment
determinant to vanish. The other direction failed.

On six columns, 3,603,600 possible assignments left 240 after
sampling and 15 distinct minor equations after normalization.
On five planar points, 151,200 assignments left 120 and five
distinct equations. Both targets extend the original maps.
These are public tests. Comparing the five equations with a
fresh search found ten independent cubic relations. Two of the
five transferred equations had the same leading product.
Next, reduce the equations together and try affine combinations
of points.

## Study 536. Generate equations with midpoints

Take four disjoint nonempty groups of labels. Use one or two
labels per group. Use the point itself for a singleton and the
midpoint for a pair. For each pair of groups average all squared
distances across the groups. For each group of size two subtract
one quarter of its internal squared distance. Expansion shows
this is the squared distance between the two group means.

Substitute these six linear expressions into the learned four-point
equation. [The generator](../../crates/discover/src/bin/polarize.rs)
takes arbitrary linear substitutions. It keeps a basis of the
resulting polynomials and computes linear combinations for the
others. Here the search used at most two pairs.

| Points | Substitutions | Independent outputs in search |
|---:|---:|---:|
| 4 | 1 | 1 |
| 5 | 15 | 10 |
| 6 | 120 | 50 |
| 7 | 560 | 175 |

The test at seven intentionally omits three simultaneous pairs.
An initial check incorrectly indexed those absent substitutions
as a final block. The corrected index uses the six-label limit.
The totals are dimensions of equation spaces. They do not count
independent mathematical discoveries.

## Study 537. A basis for every number of planar points

Let D_ij be the squared distance between real planar points i and j.
Treat the D_ij for i<j as separate formal variables. An equation is
a homogeneous cubic in these variables that vanishes for every
choice of coordinates. Its support is the set of point labels it uses.
Write C(n,k) for the number of k-element subsets of n labels.

**Result.** For n ≥ 1 the dimension of this space of equations is

    C(n,4) + 5 C(n,5) + 5 C(n,6).

A basis uses the four-point equation from study 534, with at most
two disjoint pairs replaced by their midpoints. For each ordered
subset in increasing order use the same selected substitutions.
There is one on four labels, five on five labels and five on six.
Using the original points alone misses the last two terms.

### Count all possible equations

Translate one point to the origin. Write g_ij for the dot product
of the remaining vectors i and j, including i=j. This is an
invertible linear change of formal variables since

    D_0i = g_ii,    D_ij = g_ii + g_jj − 2 g_ij.

A product of three g entries uses at most six vector labels.
Every coordinate monomial in its expansion uses exactly those
labels. Therefore cancellation is possible only within the same
set of labels. For one fixed set of size k the
[rank reader](../../crates/verify/examples/gram_dimension.rs)
enumerates every unordered triple with repetition of the symbolic
entries g_ij using the full set. It expands the dot products and
uses rational elimination on their coefficients.

| k | Products | Rank | Dimension of equations |
|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 8 | 8 | 0 |
| 3 | 29 | 28 | 1 |
| 4 | 52 | 46 | 6 |
| 5 | 45 | 35 | 10 |
| 6 | 15 | 10 | 5 |

Rational and real ranks agree since the matrix has integer entries.
Multiply the last column by C(n−1,k) and sum. Pascal's identity
gives the formula above.

### Show that the selected equations suffice

Use the [local substitutions](evaluation/independent/polarize.json.gz)
in the order specified by the [test](evaluation/independent/polarize.py).
The check in the original distance variables retains only terms
that use every label of the subset. On these terms the ranks are
1, 5 and 5. In a proposed dependence take a largest subset with
a nonzero coefficient. Terms using all its labels cannot come
from a smaller or different subset of the same size. Local
independence therefore contradicts the proposed dependence.
The number of independent equations equals the full dimension.

### Scope and prior work

The rank method and the four-point equation have established
precedents. [Borcea, Theorem 4.3 and Corollary 4.4](https://arxiv.org/pdf/math/0207110#page=15)
relate distance coordinates to a Gram matrix and give equations
from its minors. This proof counts the vector space of cubic
equations. It does not count the dimension of the configuration
space. Searches for planar distance ideals, mixed minors,
Cayley–Menger equations and midpoint bases did not establish
priority for the selected substitutions. Count one construction.

The 11 local laws passed two checks each. One substitutes the
actual squared distances. The other identifies the law with the
four-point equation on the requested groups. All 22 changed
identities and three dependent lists failed. Both checks use
L0 polynomial identities. The rank reader uses independent exact
elimination. The argument that these local results apply to every
n is written. The first direct replay was slow. Rebuilding the
same polynomial as a balanced sum of rational terms completed
the replay. The older run was stopped.

    cargo build --offline --release -p discover --bin polarize -p verify --example gram_dimension --example implicit
    python3 -I tools/v9/evaluation/independent/polarize.py --search
    sh tools/v9/replay_implicit.sh
