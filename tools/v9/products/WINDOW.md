# How long can a polynomial transition hide information?

A system with three state variables and a transition matrix of degree at
most D needs at most **3D + 3 observations** to determine every later
output. Some systems need exactly this many. For example, the following
degree-one matrix needs six observations.

```text
        [ 1   n    1   ]
M(n) =  [ 0   6    4−n ]
        [ 0  −6    0   ]
```

We observe the first coordinate of X(n), starting at zero. The initial
real column X(0) is free. The transition is X(n+1) = M(n) X(n).
The matrix is known. The degree is the largest degree in n of any entry.
A sequence of known inputs of arbitrary shape falls outside this result.

Determining future outputs can be easier than recovering X(0). For
example, a zero transition erases every initial coordinate after one step.
If the observations ever determine X(0), the same bound applies to recovery.
Otherwise no number of observations suffices for recovery.

## Upper bound in any dimension

For r state variables, the bound is

```text
r + D r(r−1)/2.
```

Here is a written proof. Let e select the first coordinate. Form rows
R₀(n) = e and Rᵢ₊₁(n) = Rᵢ(n+1) M(n). Row i gives the output at n+i
from the state at n. Its entries have degree at most iD.

Work first over the field of rational functions of n. Let k be the
first index where Rₖ depends on the preceding rows. Then 1 ≤ k ≤ r.
Shift that relation by one and multiply on the right by M(n).
This puts Rₖ₊₁ in the span of R₁ through Rₖ. Induction puts every
later row in the span of the first k rows. No matrix inverse is needed.

Some k-column determinant of the first k rows is a nonzero polynomial.
Its degree is at most B = D k(k−1)/2 by the row degrees. A nonzero
polynomial of degree at most B has at most B distinct roots. Thus some
integer j from 0 through B gives a nonzero determinant.

Rational coefficients in the relations can have poles at j. To avoid
evaluating them there, append any later row to the first k rows.
Every determinant of size k+1 is identically zero as a polynomial.
It stays zero at j. Since the first k rows are independent there,
they determine all later outputs from X(j). For k = r this follows
directly from full rank. The prefix of j+k observations from time zero
therefore determines all future outputs. This proves the bound.

## A construction that reaches the bound for three variables

Take any integer D ≥ 1. Put p(n) = nᴰ and let F(n) be the product of
n−i for i from 0 through 3D−1. Divide F by p(n+1) to obtain quotient
L and remainder R. Choose t among 0 through 3D so Q = L+t has no
zero on those 3D integers. Each integer rules out at most one t.

Divide Q by p(n) to write Q = A + p B with degree of A below D.
Set C = R − t p(n+1). The degrees of B and C are at most D. Use

```text
       [ 1   p   1 ]
M(n) = [ 0   A  −B ]
       [ 0   C   0 ].
```

Two equal initial outputs and two equal outputs at time one restrict
the initial difference to a multiple of (0,1,−p(0)). At step n the
matrix sends (0,1,−p(n)) to (0,Q(n),C(n)). Since

```text
p(n+1) Q(n) + C(n) = F(n),
```

each step up to n = 3D−1 takes this hidden direction to a nonzero
multiple of the next hidden direction. At n = 3D the right side is
nonzero. The difference first appears in the output at time 3D+2.
Counting from zero gives exactly 3D+3 observations. For D = 0 a
constant shift of coordinates needs three observations.

## What the software checks

The proof for arbitrary r and D above was derived by hand. It has no
general machine certificate. The [Rust generator](../../../crates/discover/src/generalize/window.rs)
uses the construction and searches for the first independent window.
The [verifier](../../../crates/verify/src/window.rs) covers individual
matrices with 2 to 4 variables, degree at most 4, no free parameters
and integer values at its test points. It computes rows in reverse order.
It checks the rank at j and checks dependence of the next row on a grid
with one more point than the degree bound for the larger determinants.
It then checks the rank of the full prefix, the claimed shortest prefix
and the prefix one observation shorter. This also handles singular matrices.

The [saved examples](windows.json) need 6, 9, 12 and 15 observations.
They count as one construction. The audit checks 60 other systems by
direct rank calculations, including eight steps beyond the bound.
Fifteen allowed full recovery and 45 did not. Reproduce with

```sh
cargo build --release -p discover --bin window -p verify --example window_replay
python tools/v9/products/check_window.py
cargo test --workspace --lib generalize::window
```

## Prior work and limits

An initial search covered time-varying observability, polynomial degree
bounds, cyclic vectors and zeros of solutions of difference equations.
[Silverman and Meadows](https://doi.org/10.1137/0305005) and a
[paper on total observability in discrete time](https://www.sciencedirect.com/science/article/pii/S240589631730544X)
are leads. Access to the full texts was incomplete. This search does
not establish priority. The construction in dimension three does not
show that the upper bound is sharp in dimension four or higher.

## Four variables at degrees 1 through 4

The [second generator](../../../crates/discover/src/generalize/sharp.rs)
targets the upper bound 6D+4. For D = 1, 2, 3, 4 the independent
verifier gives 10, 16, 22, 28 respectively. The same audit regenerates
both sets of examples. It rejects 32 altered certificates in total.

Here is the design before clearing denominators. Write p = nᴰ and
use a plus sign in a subscript to mean a shift by one. The first row
is (1,1,p,0). The lower three entries of the first column are zero.
Call the remaining three by three block S. Construct it so that

```text
    [ −p  0 ]   [ f − p₊ a   1 + p₊ ]
S   [  1  0 ] = [     a        −1   ]
    [  0  1 ]   [     c         b   ].
```

Polynomial division by p gives the first two columns of S from the
first column on the right. The first three equal observations leave
the direction (0,−p,1,−f). The transition takes this to

```text
(0, −p₊(f+a), f+a, c−bf).
```

The next hidden direction persists when f₊(f+a) + c − bf = 0 and
f+a is nonzero. Target the product of n−i for i from 0 through 6D−1
as the left side. The generator first matches its leading coefficients
by changing f. It sets a to the quotient of f by p₊. It then solves
linear equations for corrections of degree at most D to a and b.
The remaining coefficients give c. One common integer scale clears
all denominators. This scales each observation row by a nonzero number
and preserves rank.

These are search instructions. The verifier does not assume that
the linear equations have a solution or that f+a stays nonzero.
It checks each final matrix by direct rank. The [extended proof](FOUR.md)
changes the starting polynomial and permits a scale parameter. It proves
existence at every degree. It leaves the original fixed choices open.
