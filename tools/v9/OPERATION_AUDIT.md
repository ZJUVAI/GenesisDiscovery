# Which proof steps do the finite operations need?

## Study 427. Test the contribution of each step

[Study 200](evaluation/methods/RESULTS.md) found one sampling method
for ten operations. Here the question concerns the proof after the
learner has stopped. The [Rust checker](../../crates/verify/src/families.rs)
receives a proposed polynomial and a source object. It has no sample
grid. Each input describes a law for all positive p and q.

The [audit](operation_audit.py) checks the original input digests,
regenerates the public objects and replays the first saved order.
For each answer it adds and subtracts the term below. It also adds
q−p, which escapes every test on the diagonal. All 40 original
answers passed. Each row had four nonzero terms. All 120 edits failed.

| Operation | Change to the answer, up to sign | Proof step in the checker |
|---|---|---|
| Area | First triangle in the fan | Expand the boundary into triangles |
| Independent sets | Weight of a forbidden pair | Split on a vertex and exclude its neighbors |
| Paths | Difference between two path costs | Enumerate paths and check an attained lower bound |
| Operators | Product with two adjacent unlike factors removed | Move a derivative past multiplication by the variable |
| Rotations | Contribution of one full cycle | Average fixed words by cycle lengths |
| Jobs | Change from swapping two jobs | Check adjacent exchanges for the whole domain |
| Distance | Squared component along the first vector | Remove orthogonal projections |
| Signs | Contribution of the all-positive outcome | Sum over the finite probability space |
| Maximum | Difference from the value at zero | Divide the gap twice at the proposed maximum and check its sign |
| Determinant | First entry times its minor | Expand along a row with alternating signs |

The changes test sensitivity to mathematical terms. They cannot
prove that only one proof exists. Paths and maxima overlap with the
earlier general bound and witness step. Area and determinant both
use signed minors. A direct expectation can reduce to enumeration.
Keep these cases separate from the [27 earlier candidates](INVENTORY.md).
The clearest additional mechanisms are vertex removal, operator
commutation, rotation averaging, adjacent exchange and projection.
They have separate arguments. All five are supplied by the verifier.
The learner did not extract them. This test gives no extra transfer
groups or distinct formula count.

    cargo build --locked --offline --release -p verify --example family_replay
    python3 -I tools/v9/operation_audit.py
