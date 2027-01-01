# Six targets with fractional linear transformations

Run bash run.sh /tmp/mobius-out with GCC, OpenMP, GMP, Python 3 and mpmath.
Use up to 24 threads. See catalog.md, representatives.csv and formulas.csv.
The code is a standalone numerical experiment outside the Rust verifier.

Use (aC+b)/(cC+d) = A(0)/(B(0)+A(1)/(B(1)+...)).
Each polynomial has degree at most two. All ten integer coefficients
range from -10 to 10. For the four left-side coefficients, remove zero
determinants, common divisors and opposite signs. Use 87104 matrices
for each of e, pi, ln 2, zeta(2), zeta(3) and Catalan. All 522624
target keys at scale 10^12 are distinct. No independent prefix is added.
The shift C-k is included. Signed polynomial tuples are counted before
structural grouping. No proof or priority claim is made.

The three rows in counts.txt separate linear/linear, new quadratic/linear
and new quadratic/quadratic tuples. The columns count zero head, terminating,
zero denominator polynomial, two interval exclusions, reserved, pending,
slow, oscillatory, oscillatory boundary, and constant boundary cases.
The main filter maps exact tail intervals through integer prefix matrices.
It reuses the adaptive filter. The slow branch checks integer polynomial
barriers for both denominator signs. All its survivors have square leading
coefficients. tails.py tightens the bounds with two rational tail functions.
It checks both residual signs by shifting to n=8192. The limiting tail is
between these functions by positivity and convergence of these positive
tails. Reverse the transform for both endpoints. The fast branch requires
two adjacent truncations and a separate deeper reverse evaluation.
Check absolute error below 10^-300 after inversion against independent
constant series. The 754498 oscillatory rows use numerical stress tests at
six depths. Check 26 near matches again. The same 24 periodic poles as in
the original box remain. A full independent reverse scan gives 166 near
matches, including 20 excluded by interval bounds. It misses 38 slow hits.
These screens do not certify that no other limiting identity exists.

For grouping, transform B(0)+A(1)/(...) to A(0)(cC+d)/(aC+b).
Compare exact normalized prefix matrices and the rational functions
A(n)/(B(n-1)B(n)) at matched offsets. Thirteen points suffice by degree.
groups.json records each match. shifts.py checks representative offsets
12 through 40. More general identities or transformations can merge groups.
Do not infer mathematical independence. Rows 1, 4 and 27 contain old hits.
