# Series registry

This is a derived index. The original catalogs and proofs stay frozen.
Run from the repository root.

    cargo build --locked --offline --release -p verify --example v8_replay --example series_links --example odd_square --example series_lift -p discover --bin series_reduce --bin odd_square
    python3 -I tools/v9/formulas/registry.py --search
    python3 -I tools/v9/formulas/registry.py --show 138
    python3 -I tools/v9/formulas/registry.py --show square:1:1:1/3

Omit `--search` to check the saved evidence without the discovery
binaries. The index at `results/v9/formulas.sqlite` is rebuilt only
after all checks pass. Never use that file as proof input.

## Study 541. Why the catalog stopped at 155

The [V7 screen](../../../docs/HISTORY.md#152-search-results-and-replay)
tested 127,698,546,360 combinations within a bounded grammar against
18 targets. It proposed 136,978 candidates. Integer interval checks
kept 1,359 with a residual below 10^−500. The screen can miss matches.
The [archive](source.jsonl.gz) contains all these numerical matches.
It is pinned by its uncompressed digest. Its retained subset must
agree with the original source before any proof can be attached.

The [reducer](../../../crates/discover/src/bin/series_reduce.rs)
works on sparse vectors from the V7 partial fraction expansion.
For a row stating S = q T, use S/q − T as its residual. Elimination
records the exact factor of every earlier retained residual.
The [independent reader](../../../crates/verify/examples/series_links.rs)
starts from the raw terms. It checks the constants at n=0 and
the target names separately. At positive n group by factorial
product, geometric rate and harmonic atom. Multiply each rational
coefficient by a common denominator of degree D. The numerator
degree is at most D+1 since at most one extra n can occur.
The reader checks D+2 positive integers. No denominator vanishes
there. The polynomial is zero identically. The bound |z|<1 gives
absolute convergence since the remaining factors grow at most
polynomially. Thus these finite checks justify each dependency.

There were 32 repeats and 1,172 other combinations. All 1,204
dependencies passed and all 1,204 changes failed. The only
unresolved entries are v7:138 and its duplicate match:736.
The 1,357 proved records include consequences of earlier proofs.
They provide no extra independent discovery credit.

### Link meanings

| Relation | What the link asserts |
|---|---|
| same_normal_form | Same normalized residual after partial fractions |
| linear_term | One coefficient of a joint derivation. Use all outgoing links of this type together |
| same_goal | Same formal statement in the named proof system |
| same_proof | Same normalized proof record. The original summands can differ |
| uses_proof | A replayed dependency of one proof method |
| rule_training | Input used to infer a rule. No assertion of equivalence |
| integrates | Apply one more series integration to the parent |
| specializes | Evaluate a parameter law at a specific point |
| scaled_sum | Divide both denominator coefficients by g. Scale the sum by 1/g² and replace r by r^g |

A shared target, matching decimal digits or lack of a database hit
does not establish equivalence or priority. The index does not decide
general changes of summation index or arbitrary analytic identities.
The priority field defaults to unassessed. No status in the proof
column grants priority. This first release indexes the V7 series
and the specified V9 extensions. Other project archives remain
outside this index.

## Studies 542–543. Integrate the verified series again

Let j ≥ 2 and m,d ≥ 1 be integers with b=(j−1)d/m a positive
integer. Take real r>0 with j r^m < 1. Set t=r^m, x=r(1−t)^((j−1)/m)
and z=x^m. We seek

    S = sum over n≥1 of binom(jn,n) z^n / (mn+d)².

Let a be the representative of d modulo m in 1 through m.
Write L(r) for the integral from 0 to r of v^(a−1)/(1−v^m) dv.
The [search](../../../crates/discover/src/bin/odd_square.rs) gives
a polynomial V and constant C such that

    S = [r^a V(t) + C L(r)] / x^d − 1/d².

For example j=3, m=2, d=1 and r=1/3 give

    sum over n≥1 of binom(3n,n) (64/729)^n / (2n+1)²
      = (19 − 27 log 2) / 8.

### Analytic argument

[The binomial generating function](../BINOMIAL_LOG.md#generating-function)
is D=1/(1−jt). Lagrange inversion there also works for integer j≥2.
The small branch gives z below the radius of convergence. On compact
subintervals the series and the integrated series converge absolutely.
First integrate x^(d−1)D in x from zero. The substitution above gives

    J'(r) = r^(d−1)(1−t)^(b−1),    J(0)=0.

Thus J=r^a U(t) with U a polynomial. Integrate J/x in x from zero.
The result K is x^d (S+1/d²), since each integration divides the
coefficient by mn+d. In r coordinates the equation for K becomes

    (1−t) K'(r) = r^(a−1) (1−jt) U(t).

Divide (1−jt)U(t) by 1−t. The constant remainder is
C=(1−j)U(1). Integrate each monomial of the quotient to obtain
r^a V(t). The remaining term integrates to C L(r). Both terms
vanish at zero. This proves the formula for the stated domain.
Integration by parts in the integral for J(1), or the substitution
t=r^m followed by repeated integration by parts, gives

    C = −(j−1) m^(b−1) (b−1)! / product from i=0 to b−1 of (d+mi).

Here J(1) refers to its polynomial continuation.

### What was checked

[Positive odd shifts](../ODD.md) gave 138 parents at rational points.
For m=2 and odd d, L is half the logarithm of (1+r)/(1−r).
The [point reader](../../../crates/verify/examples/odd_square.rs)
reconstructs the first primitive from the second, checks its derivative,
and checks the rational and logarithmic coefficients separately.
All 138 passed. All 690 changes failed. Independent rational
intervals agreed with series and logarithm tails below 10^−32 each.

For 2≤j≤25, 1≤m≤6 and 1≤d≤15 there are 2,160 triples.
The domain also requires integral b with 1≤b≤72. Exactly 973
triples qualify. Let g=gcd(m,d). The triples (j,m,d) and
(j,m/g,d/g) use the same z after replacing r by r^g. The first
series is the second divided by g². Substitution in L contributes
one factor 1/g. The coefficient C supplies the other. Thus only
429 triples need discovery. The other 544 are scaled copies.

The [independent reader](../../../crates/verify/examples/series_lift.rs)
rebuilds the first derivative by repeated polynomial multiplication.
It checks the second identity coefficient by coefficient on every
triple, including all scaled copies. The product formula for C
was also checked on all 973. All 1,951 mutations and invalid
inputs failed. These symbolic records carry level checked.
The analytic argument is written. The 138 earlier point proofs
bind to 69 of these parameter laws. This is one construction.
No claim of mathematical novelty follows.
