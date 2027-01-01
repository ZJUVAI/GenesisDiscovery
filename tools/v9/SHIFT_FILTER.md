# Study 267. Which starting points are possible?

A proof by telescoping cancels successive terms. Its boundary must
give the term we want to sum. We tested one class of boundaries.

Write (u)ₘ for m consecutive factors from u. For m negative use
1/(u+m)_{−m}. Take any finite product of integer powers of

    (β + b x)_{a N}

with rational β and integers a,b. Allow rational functions of N,x
as extra factors. Divide its first nonzero Laurent coefficient at
x=h by that at x=−cN. This coefficient is the leading term in the
local expansion, including at a zero or a pole. Here h is rational
and c is an integer. Allow an overall sign. Require both coefficients
to exist and be nonzero for all sufficiently large N.

## Necessary condition

Let vₚ count factors of prime p in the numerator minus those in the
denominator. If p does not divide the denominator of h, the order
vₚ of the boundary is O(log N).

For each product, compare β+bh+j with β−bcN+j over the same range
of j. Negative lengths reverse the powers. If p divides the reduced
denominator of β, the two orders are equal term by term. Otherwise,
for each pᵗ the indices divisible by pᵗ form one residue class on
each side. Their counts differ by at most one. Omit exact zeros,
which changes each count by at most one. A zero contributes the
fixed leading coefficient b. Nonzero numerators have size O(N).
Thus only O(log N) powers contribute. A fixed rational function
also contributes O(log N), since its leading coefficients at these
positions are ratios of polynomials in N.

For catalog powers A,B,C,D and rate z, put

    r = |z| / (4^A 27^B 64^C 432^D).

The term has order N vₚ(r) + O(log N). Each binomial has order
O(log N) because the factorial floor counts differ by at most one
per prime power. Hence each prime in r must divide the denominator
of h. This argument does not cover an extra exponential or a sum
of separate boundaries.

## Checks

[Python](shift_filter.py) checks the source rows and calculates orders
from the rising factorial offsets. A reduced offset with denominator
divisible by p contributes −vₚ(denominator) per step. Other offsets
contribute 1/(p−1) up to logarithmic total error. The balanced product
cancels the common baseline. [Rust](../../crates/verify/examples/shift_filter.rs)
checks the prime sets directly from r. All 99 sets agreed. All 99
changed sets failed. The argument above is a written proof of the
filter. These computations check its inputs and outputs.

[Results](shift_filter.json) leave 13 integer starts possible.
39 rows require 2 alone, 17 require 3 alone, 28 require both,
and one each require {2,5} and {3,5}. Row 138 needs 2. Row 136
has no required prime. Row 87 needs 3 and already fails the
[integer slope test](DOUGALL.md). Known controls 129 and 132 use
a half start and require 2. Row 140 permits its integer start.
No series changed evidence level.

    cargo build --offline --release -p verify --example shift_filter
    python3 -I tools/v9/shift_filter.py
