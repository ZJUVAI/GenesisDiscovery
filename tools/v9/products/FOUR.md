# Four variables can require 6D + 4 observations

## Claim and scope

For every integer D ≥ 0, there is a four by four matrix M(n) of
integer polynomials of degree at most D with the following property.
Set X(n+1) = M(n) X(n). Observe the first coordinate starting at X(0).
Exactly 6D + 4 consecutive observations are necessary and sufficient
to determine the entire initial column.
The [upper bound](WINDOW.md#upper-bound-in-any-dimension) is therefore
sharp in dimension four.

This is a written proof of existence. It uses a change to the earlier
construction. It does not assert that one fixed choice of the search
parameters works at every degree. The software checks individual
matrices. It does not certify the proof for all degrees. Priority is open.

## 1. Reduce the claim to polynomial identities

For D = 0 use a cyclic shift of four coordinates. Assume D ≥ 1.
Write g₊(n) = g(n+1). Put

```text
F(n) = n(n−1)...(n−6D+1)
p(n) = nᴰ / t
```

where t is a nonzero rational number to be chosen. We seek rational
polynomials f, a, b, c with degrees at most 3D, 2D, D, 2D respectively.
Require the following conditions.

1. The degree of f − p₊ a is at most 2D.
2. f₊(f + a) + c − b f = F.
3. f(j) + a(j) is nonzero for every integer j from 0 to 6D−1.

Use the following block matrix. The top row is (1,1,p,0). The first
column below the top row is zero. Choose the lower right block S so that

```text
    [ −p  0 ]   [ f − p₊ a   1 + p₊ ]
S   [  1  0 ] = [     a        −1   ]
    [  0  1 ]   [     c         b   ].
```

For each entry q of the first column on the right, divide q by p.
Use the negative quotient and the remainder as the first two entries
of that row of S. This gives degree at most D. The third column is
already specified. Multiply the whole matrix by a common positive
integer to clear denominators at the end. That operation scales the
output at time i by the i-th power of the integer. It preserves rank.

For the unscaled matrix the first two zero observations at times n and
n+1 require a state (0,−p y,y,z). The observation at n+2 is f y + z.
Thus the first three zero observations leave exactly the line spanned
by L(n) = (0,−p(n),1,−f(n)). Direct multiplication gives

```text
M(n) L(n) = (f(n)+a(n)) L(n+1) + F(n) (0,0,0,1).
```

Through step 6D−1 a nonzero difference on the line stays nonzero and
hidden. At step 6D the added term appears. At time 6D+1 this term is
in the fourth coordinate. Two further steps put it in the output
with coefficient one. The first difference is at time 6D+3. This
proves the required count once we have the three conditions.

## 2. Set the highest coefficients

Use t = 0 only to study a polynomial family of linear equations.
No transition matrix is evaluated at t = 0. Start with the monic polynomial

```text
f₀(n) = (n−1)(n−3)...(n−6D+1).
```

Then (f₀)₊ f₀ = F. For any monic f of degree 3D define A(f) to be
t times the quotient of f by (n+1)ᴰ. At nonzero t this is exactly
the quotient of f by p₊. Write a = A(f) + U, with deg U ≤ D.
This gives condition 1.

Starting with f₀, match the coefficients of f₊(f + A(f)) to F at
degrees 6D−1 down through 4D+1. At degree 6D−i, add half the missing
coefficient times n^(3D−i) to f. The change contributes once through
each monic factor of f₊ f. Its square has smaller degree. The change
through f₊ A(f) has degree at most 5D−i. Earlier matches are unchanged.
All coefficients of the resulting f are polynomials in t over the
rationals. At t = 0 each correction vanishes, so f still specializes to f₀.

## 3. Show that the middle equations have full rank

The remaining equations above degree 2D specify the coefficients of

```text
f₊ U − f b
```

at degrees 2D+1 through 4D. There are 2D equations in 2D+2 coefficients
of U and b. We also need the freedom to change U(j) at each of the
6D specified integers. We first prove both facts at t = 0.

Divide by f₀. Since f₀ is monic of degree 3D, vanishing of the indicated
coefficients is equivalent to vanishing of the powers from nᴰ down to
n^(1−D) in the expansion of ((f₀)₊ / f₀) U − b at infinity.
The polynomial part fixes b uniquely. At the roots x = 1,3,...,6D−1,
the simple fractions of (f₀)₊ / f₀ have weights

```text
w(x) = f₀(x+1) / f₀'(x) > 0.
```

Each other root contributes factors with the same sign above and below
the fraction. After multiplication by U, the coefficients of n^(−1)
through n^(1−D) vanish precisely when

```text
sum over x of w(x) U(x) x^i = 0      for i = 0,...,D−2.
```

For D = 1 this list is empty. The D−1 equations are independent.
Otherwise some nonzero polynomial H of degree at most D−2 would give
zero weighted sum against every U of degree at most D. Taking U = H
is impossible because the weights are positive and H cannot vanish
at all 3D roots. This proves rank (D+1)+(D−1) = 2D.

For any fixed j, the functional U ↦ U(j) is independent of those
moment equations. Otherwise U(j) would equal the weighted sum against
some H of degree at most D−2 for all U. For D = 1 the assertion follows
by taking U = 1. For D ≥ 2 take U(n) = (n−j)² H(n). The sum can vanish
only if H vanishes at every root except possibly j. Thus H = 0.
Now U = 1 gives a contradiction. It follows that appending U(j) to
the middle equations raises their rank to 2D+1.

## 4. Choose rational values and finish

For each j there is a determinant of size 2D+1 in the augmented
coefficient matrix that is nonzero at t = 0. Each determinant is a
polynomial in t. Together they exclude only finitely many values.
Choose t = 1/k for a positive integer k outside those exceptions.
The middle equations are then solvable over the rationals for the
required right side. Each evaluation U(j) varies on the solution set.
Condition 3 excludes only finitely many proper affine lines in the
two-dimensional solution set. A rational choice outside them exists.

More explicitly, take a particular solution and two independent
homogeneous solutions. Add z times the first and z² times the second.
Each forbidden equality rules out at most two z values. One of the
integers from 0 through 12D works. Finally set

```text
c = F − f₊(f+a) + b f.
```

All powers above 2D have canceled. This gives condition 2 and completes
the construction. The existence proof permits a finite search over k
with no preset cutoff. The implementation tries k from 1 through 8.

## Independent checks

The [search](../../../crates/discover/src/generalize/sharp.rs) constructs
the coefficients. A [general linear solver](../../../crates/discover/src/generalize/avoid.rs)
excludes a finite list of unwanted equalities. The independent
[recovery checker](../../../crates/verify/src/window.rs) uses no identities
from the construction. It follows one initial difference forward until
the first nonzero output. It computes four observation rows backward
and checks their independence with exact integers. A separate Python
audit computes determinants from forward products.

```sh
cargo build --release -p discover --bin long_window -p verify --example recovery_replay
python tools/v9/products/check_long.py
```

## Literature check

The search covered discrete observability, bounds on initial zeros,
polynomial matrix recurrences, cyclic vectors and degree bounds for
shifted matrices. In [Gaillard, Theorem 3](https://arxiv.org/pdf/2601.08522),
take the shift case with T = M transposed and a the first coordinate
column. The resulting matrix contains the same observation rows after
transposition. That theorem bounds the McMillan degree of this matrix.
The construction here asks for a specific sequence of consecutive
rank failures while the hidden initial difference survives. I found
no proof of that construction in the cited theorem. This comparison
does not establish priority. See also the [earlier search](WINDOW.md#prior-work-and-limits).

## Results for individual matrices

All [16 saved cases](long_windows.json) passed independent replay.
They use k = 1. Their counts run from 10 to 100 in steps of six.
The audit also rejected five changes per case. To replay the saved
matrices without running the search, use these commands.

```sh
cargo build --release -p verify --example recovery_replay
python tools/v9/products/check_long.py --replay-only
```

The first choice of free coefficients exceeded the 1,024-bit limit
for three degrees. The [second search](../../../crates/discover/src/generalize/compact.rs)
reduces common denominators by integer row operations on solutions
of the middle equations. It then projects the particular solution
onto the two free directions together and subtracts integer multiples.
The result stays in the same affine space. The independent verifier
checks the entire resulting matrix. Set `WINDOW_STATS=1` when running
the search to display the largest coefficient size for each attempt.

| Degree | First choice in bits | Revised choice in bits | Minimum observations |
|---|---:|---:|---:|
| 14 | 1,117 | 636 | 88 |
| 15 | 1,303 | 740 | 94 |
| 16 | 1,491 | 838 | 100 |

The 16 matrices illustrate one family. They do not give 16 independent
theorems. The upper bound of 16 on the degree is a software limit.
