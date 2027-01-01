# Adaptive filter for the six-target experiment

Run `bash run.sh /tmp/pcf-run` with GCC, OpenMP, GMP, Python 3 and mpmath.
This research tool runs outside the Rust verifier. The primary search reads
no prior formulas. finish.py compares results to baseline.csv after search.
Its assertions and pi_bound.py are regression checks for this fixed box.
An unexpected survivor requires separate review. No novelty claim.

For n starting at 0 use k + A(0)/(B(0)+A(1)/(B(1)+...)).
A and B each have three integer coefficients in descending order, each
from -10 to 10. The same range applies to k. The targets are e, pi, ln 2,
zeta(2), zeta(3), and Catalan. Compare within each target under finite
prefix changes, index shifts and level scaling. The two e tails have opposite
eventual signs of A(n)/(B(n-1) B(n)). All three rows have numeric evidence.

The three counts.txt rows separate the nested degree boxes (1,1), (2,1),
(2,2). Columns indexed from zero are zero head, terminating, zero B, early
interval exclusion, further interval exclusion, reserved, pending, slow,
oscillatory, oscillatory boundary, and constant boundary. There are 85766121
tuples and 77117280 nondegenerate ones. scan.cpp uses exact prefix matrices
and tail bounds. A pole in the input interval gives two exterior rays.
The target grid uses padded integer endpoints at scale 10^14. verify.py
checks the digits by series and a separate high precision library.

For quadratic B use |tail_i| <= 4 at i >= 21 by backward induction. For
linear B with slope magnitude m and eventually positive A use the sign of
B and magnitude <= 16i. For negative A check the invariant bound m*i/2.
At the repeated root m=2r, normalize B=2ri+g. A lower barrier -ri+h
and upper barrier 0 apply when h(h+g-r) <= c+(b-r(r-g))*i with A=-r²i²+bi+c
and nonnegative slope on the right. At zero slope the larger real root
h(h+g-r)=c gives the exact limiting tail -ri+h. Indeed, the error from
a zero terminal tail stays positive at large indices. Its reciprocal
obeys u_i=((ri+g-r+h)u_(i+1)+1)/(ri-h), so the harmonic sum forces the
error to zero. The constant and algebraic boundary tests compare the
quadratic residual against all shifted reference values.

For positive quadratic A and constant B normalize B=f>0. slow.py proposes
two rational functions p(i)/(D*i²) near sqrt(a)*i. It tests each against
two successive tail maps. Exact forward differences of the cleared
residual (degree at most seven) certify its sign at every integer from
the cutoff onward. This gives a lower and upper barrier for the increasing
two-step map. The positive tail converges by the continued fraction
criterion for unit numerators: both parity subsequences of the normalized
denominators are asymptotic to positive multiples of 1/i, by the product
of successive A ratios. The bounds thus apply to the limit. Sign symmetry
pairs 79620 rows into 39810 jobs. Only one signed row survives. pi_bound.py
checks its interval against a separate Machin series to 300 decimal places.

stress.cpp uses six truncations (999,1000,4095,4096,8191,8192) on 754498
oscillatory cases. Of these, 24 have exact projective periods 3 or 6.
The other 754474 have no stable target match in this test. This last
screen is numerical only. No exhaustive proof of absence follows.
reverse.cpp independently scans all tuples with a loose threshold.
Of 12 candidates, 9 fail exact interval checks. The remaining 3 match
the prior corrected list. No new groups were found.
