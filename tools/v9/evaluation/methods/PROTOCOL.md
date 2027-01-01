# Frozen sample order across mathematical operations

## Question and scope

Does the Lines order chosen by the six [public pilot tasks](../../SAMPLING.md)
save observations on other operations? Freeze the orders, scoring and
groups before generating test inputs. No tuning after opening them.
Do not add these public development tasks, earlier optimization cases
or any V7 data to the test. The new test uses synthetic inputs.
It measures transfer of sample selection. It cannot establish transfer
of the underlying mathematical proofs.

## Groups and dependencies

Use four cases per operation. Keep each operation together. Require
different mathematical definitions, certificates and source instances.
All tasks share arithmetic, polynomial interpolation and the observation
interface. Check dependencies again against the implementation. Merge
any groups that share a defining operation or depend on the same proof.
Do not replace a failed group. Report counts before and after this audit.

| Operation | Point evaluation | Proof for all positive parameters |
|---|---|---|
| Signed double area | Sum oriented edges of a moving polygon | Sum determinants in a triangle fan |
| Weighted independent sets | Enumerate vertex subsets | Split on inclusion of a vertex and remove its neighbors |
| Least path cost | Relax edges of an acyclic graph | Bound all paths by exact polynomial inequalities and exhibit equality |
| Differential operators | Act on a monomial, one operator at a time | Move derivatives past multiplication using the product rule |
| Rotation classes of words | Enumerate least cyclic representatives | Average fixed words over rotations |
| Weighted completion time | Compare job orders | Verify an order by adjacent exchanges |
| Squared distance to a subspace | Solve the normal equations | Construct an orthogonal basis and check the residual |
| Moments of a sum of fair signs | Update moments by convolution | Expand the finite expectation over all signs |
| Polynomial maximum on a unit interval | Probe rational points | Factor the gap at a rational maximizer and check its sign |
| Determinant | Eliminate rows | Expand by permutations with signs |

The two graph tasks use different objects and operations. They must
not share a graph or reduce to a common graph recurrence. Keep the
three optimization proofs separate only if their certificates use
different arguments. Use disjoint random input streams. Generate
fresh cases only after freezing code. Store digests and all failures.
Reject duplicate source objects and report duplicate answers. Repeated
cases are controls within a group. No distinct formula credit.

## Procedure

- Freeze Lines from the saved training record. Compare Prefix, Total,
  Axes, Lines and the twelve existing shuffles (seeds 1 through 12).
  Use the existing six by six grid with p = x+1 and q = y+1.
- Allow at most 36 exact point queries per case. The isolated Rust
  learner sees the order, anonymous slots and responses to points it
  requested. It cannot read the inputs, operation, degree or proofs.
  A candidate can receive only acceptance or a request to continue.
- Try total degrees zero through five in order. When evaluations first
  determine all coefficients through a degree, check consistency on
  all points so far. Submit a consistent polynomial to the independent
  Rust verifier. Stop on acceptance. Count every requested point,
  including dependent points. Retain each attempted degree and result.
- The primary measure is the sum of queries over cases, charging 36
  on failure. Give each group equal weight. Also report success within
  36, group wins, ties and losses against Total, and the median shuffle
  total. A query saving gives no CPU claim. A lower degree can make
  the sampling problem easier. Compare the same cases in all arms.
- Replay each result and check the complete schedule and stopping rule.
  An exact polynomial identity on the full domain is required. Finite
  samples alone earn no proof credit. Keep the first run intact.
