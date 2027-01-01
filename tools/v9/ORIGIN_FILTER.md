# Study 285. Which shifts can have a rational boundary?

The [shift for row 87](HALF_ORIGIN.md) gives a nontrivial product
on the new boundary. For row 138 we tried a simpler limit. Move
the factors with a second index k so that the limiting sum uses
only reciprocal cubes. Test whether the new boundary divided by
the original one can be rational in k.

## Domain of the test

Consider products of factors (ak+b)_{dm} raised to integer powers e.
Here a and d are positive integers and b is rational. A common
step in k can clear rational slopes. Allow extra rational functions
and geometric terms in m or k. Remove factors independent of k
before applying the test. The rational factors on both boundaries
must be defined and nonzero as rational functions of k. Use
cancelled ratios throughout. For a shift −h use the rational step
ratios evaluated at m=−h. No definition of a factorial of fractional
length is needed.

Let C(t) count numerator factors minus denominator factors at offset
t modulo one in the m step at k=0. The factor above contributes e
at each (b+j)/d modulo one for j=0,…,d−1. A rational multiplier
R(m+1)/R(m) contributes zero after grouping by offset. Thus the
recorded term ratio supplies C when the fixed factors are removed.
For the catalog the counts sum to zero.

Let V(m,k) be the step ratio in k. If V(−h,k)/V(0,k) is the ratio
L(k+1)/L(k) of a nonzero rational function, then for 0<h<1

    D = C(h) − C(0) = 0
    E = sum of C(t) for 0 ≤ t < h = 0.

The test also covers translates of h by integers. Passing these two
conditions gives no proof of a rational boundary.

## Proof

Count integer offsets in the k ratio and add all fractional parts
with their multiplicities. Both quantities vanish for L(k+1)/L(k)
because translation preserves every offset modulo one. One product
contributes the quotient of (ak+b−dh)ₐ by (ak+b)ₐ. Its change in
integer count is the difference of the indicators for b−dh and b
being integers. This is exactly its contribution to D.

Write {x} for the fractional part. The sum of {(x+j)/a} for
0≤j<a is {x}+(a−1)/2 by permutation of the residues. Thus the
second change is {b−dh}−{b}. Apply the same formula with d in place
of a. The change is the sum of {t−h}−{t} over the m offsets.
Each term contributes −h and an extra one for t<h. Balance cancels
the terms −h. This proves the second condition.

For negative integer a the k step uses reciprocal factors. Reflect
their offsets to write them with positive leading coefficient.
Since {−x}=1−{x}−[x is an integer], the pair (D,E) contributed
by these factors becomes (−D,E+D). Thus D+2E is unchanged.
For mixed signs only D+2E=0 follows from this argument.

## Results and limits

The [search](origin_filter.py) takes every distinct offset and one
point inside each gap. The counts are constant inside a gap.
The [Rust check](../../crates/verify/examples/origin_filter.rs)
uses each denominator factor paired with its numerator and reduces
integer residues directly. The [results](origin_filter.json)
exclude all nonintegral shifts on 52 of 99 public rational rows
under the positive slope assumptions and with no fixed factors.
Both changes were checked on each row. All 198 damaged lists failed.
All 99 rows have a shift that passes the weaker mixed sign test.

For row 138 the counts are 2 at zero and −2 at 1/2. The pair
(D,E) is (−2,2) below 1/2, (−4,2) at 1/2 and (−2,0) above it.
Only 1/2 can work for mixed signs. The negative slopes would have
to contribute −2 of the integer change before reflection.

For the quarter parent of row 87 remove the fixed factor (1/2)ₘ/m!.
At h=1/2 the prediction is (2,−1). The actual ratio of boundary steps
is (k+7/6)(k+1)² divided by (k+1/6)(k+3/2)². Its counts agree.
This boundary required the sine product and Wallis limit. The
rational boundary test does not exclude that proof.

    cargo build --offline --release -p verify --example origin_filter --example v8_replay
    python3 -I tools/v9/origin_filter.py

## Study 286. A peak that moves to infinity

One way to meet the mixed sign conditions is to pair the factors

    B(N,m) = (1+N)ₘ / (3/2−N)ₘ.

At N=0 two copies give the factorial part of row 138 with m=n−1.
At m=−1/2 the step in N is N(N+1/2)/[(N+1)(N−1/2)].
This is the consecutive ratio of (N−1/2)/N for N≥1.
A natural test product at rate z=1/4 is

    z^m B(ak,m) B(bk,m) (2+2ck)_{2m} / (2+ck)_{2m}

for positive integers a,b,c. The last quotient is one at k=0 and
tends to 4^m at fixed m. This cancels the rate in the limit.
One could then try to fit a rational multiplier with limiting
weight proportional to 1/(2m+1)³. The following bound rules out
a summable majorant for every nonzero rational multiplier in m,k
that is defined on the grid.

### Growth test for one pair

Take 0<z<1 and let M(N) be the maximum of z^m |B(N,m)| over m≥0.
Then for positive integers N,

    lim M(N)^(1/N) = max(1, 4z/(1−z)²).

Up to m=N the successive absolute ratios increase, so the maximum
on that interval is at an endpoint. Cancel the first N factors.
For j≥0 the term at m=N+j equals

    (2N−1) (4z)^N binom(2N+j,j) z^j j!/(3/2)ⱼ.

For an upper bound use j!/(3/2)ⱼ≤1 and sum the binomial series.
For a lower bound take j=floor(2Nz/(1−z)). Then j is a mode
of the binomial distribution with 2N+j trials and probability z.
Indeed j≤(2N+j+1)z<j+1. Its probability is at least 1/(2N+j+1).
Also j!/(3/2)ⱼ≥1/(j+1). These upper and lower bounds differ from
the same exponential by at most polynomial factors. The term at
m=0 is one. This proves the limit.

Below z=3−√8 choose a slightly larger rate below the threshold.
The bounds give a uniform maximum there. Scaling back gives a
summable geometric bound. Above the threshold the peak grows
exponentially. No conclusion about summability at equality is needed.

At z=1/4 the growth factor is 16/9. In the test product put N=ak.
The second pair has absolute value at least one factor by factor
for k≥1. The last quotient also exceeds or equals one. Multiplying
by a nonzero rational function cannot remove the exponential peak.
For large k the numerator polynomial in m is nonzero as a polynomial.
Among degree plus one adjacent positions starting at the mode above,
at least one value is nonzero. After clearing constants its magnitude
is at least one. The denominator is polynomially bounded there.
A fixed number of adjacent steps changes the bound by at most a
constant factor since j/N tends to a positive constant. This excludes
dominated convergence for this product. Cancellation is still possible.

### Exact checks

The [direct scan](origin_peak.py) and [Rust checker](../../crates/verify/examples/origin_peak.rs)
agreed on 396 maxima at 44 rational rates up to 1/2. All 1,188
changed values, positions and growth decisions failed. For N=128
and z=1/4 the maximum occurs at m=212 and exceeds 10^32.
The checker finds the first j where z(2N+j+1)/(j+3/2)≤1 and
compares the term there with one. The [report](origin_peak.json)
stores the growth decision and triples of N, peak position and the
difference in bit lengths of the numerator and denominator. Exact
peak values are regenerated for replay. The asymptotic argument is
a written proof.

    cargo build --offline --release -p verify --example origin_peak
    python3 -I tools/v9/origin_peak.py
