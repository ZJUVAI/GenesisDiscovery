# V8 series discovery and proof replay

[Results by row](RESULTS.md) · [V8 history](../../docs/HISTORY.md#16-v8--automatic-discovery-of-formula-families)

V8 recovers two logarithm laws and uses them to check individual series.
The Rust search runs without a language model. The Python driver uses
SymPy for exact input conversion. The replay example reads the original
catalog separately. It has no dependency on the driver or the search.

## Reproduce

Use the workspace Rust toolchain, the cached Cargo dependencies, a working
OpenBLAS build and Python 3 with SymPy (tested with 1.14.0). Keep Python
assertions enabled. Run from the repository root.

```sh
bash tools/v8/run.sh
```

The script creates a fresh directory under results/v8. It runs two passes,
compares all output files, tests corrupted inputs and compares the generated
row index with RESULTS.md. The maximum search pool size is eight.
Cargo offline mode requires a populated cache. The native dependency of
the existing solver can require a separate source download on first build.

For independent replay, set D to one of the printed pass directories.
No search executable is required for this step.

```sh
V=target/release/examples/v8_replay
S=tools/v7/auto_series/retained.jsonl
"$V" family "$D/odd.points" "$D/group1.law"
"$V" family "$D/ordinary.points" "$D/group0.law"
"$V" search "$D/goals.json" "$D/proofs.json" "$S"
"$V" reuse "$D/composition.json" "$D/reuse.json" "$S"
"$V" search "$D/fresh.json" "$D/fresh-proofs.json"
```

A null witness makes no claim. The last command checks generated recurrence
statements. It has no catalog input. A catalog claim requires the final
source argument. The driver checks the SHA-256 recorded in PLAN.md.
Rationals use the num-rational Serde format. Polynomial coefficients start
at degree zero.

## Discovery

1. The fit command receives five exact terms at each of four points and
   the argument of the target logarithm. It searches strides 1 through 8.
   It solves rational linear systems for the first term, geometric factor
   and target. Each numerator and denominator has degree at most two.
   It rejects poles and ties at the lowest total degree. It requires a
   polynomial first term and geometric factor. A failed fit can require
   more samples. The driver does not request them automatically.
2. The groups command receives normalized recurrences. It tests a linear
   step ratio against z(dm+1)/(dm+d+1) at three points. Clearing the
   denominators gives degree at most two. It recovers rational x from
   z=x^d and aligns the slope of the first term after integer scaling by
   1 through 4. Three distinct points are required to fit a linear
   fractional target. This path uses no calibration samples.
3. The search command tries positive a+b up to 6, d from 1 through 6
   and d(a+b) at most 12. For b=0 it uses a=1. The leading step ratio
   fixes the signed geometric scale. Nine terms determine a candidate
   polynomial weight of degree at most min(5, floor(12/d)). If weights
   are ambiguous, the search tries rational factors with numerator and
   denominator at most 128. A Padé approximation reconstructs the ratio
   of two polynomials from the exponential of a formal integral. It tries
   powers 1 through 12 and degrees up to 5. Exact replay decides each case.
4. The reuse command uses the two laws recovered from the catalog.
   It clears rational exponents with a common power up to 64. Each
   integer exponent has absolute value at most 256.
5. The expand command starts from a replayed law at a fresh point. It
   uses a,b positive with a+b at most 4. Put y=1−t^d. Choosing
   L=z^(a+b)/(z−1)^b makes 1−L(1−y)^a y^b divisible by 1−z+zy.
   The quotient times c gives a polynomial weight. The generator exports
   the first term, recurrence and target. A separate invocation of search
   receives only those statements and opaque keys.

## Mathematical basis of replay

These are scoped analytic checks in [verify](../../crates/verify/src/series.rs).
They use exact rational arithmetic. They assume the elementary analysis
arguments below. They do not reduce integration or logarithms to ordered
field axioms. The L0 proof rules and the V7 evidence files are unchanged.

### Parameter law

Write S_N for the sum of c(x) z(x)^m/(dm+1) from m=0 through N−1.
The checker verifies c(0)=z(0)=0, A(0)=B(0)>0 and coefficient bounds
that imply |z|<1 and A,B>0 on (−1,1). It verifies both identities

```text
c z' = d c' z
(A'B − AB')(1−z) = c' A B
```

Differentiating the finite sum gives S_N' = c'(1−z^N)/(1−z).
The derivative of ln(A/B) minus this derivative is c' z^N/(1−z).
On the segment from 0 to any fixed x inside the domain, |z| ≤ |x| and
|c'| has a finite bound M. The error is at most
M |x|^(N+1)/(1−|x|), which tends to zero. Both functions vanish at zero.
For a fixed rational point the direct tail bound is
|c z^N| / ((dN+1)(1−|z|)). The evaluator uses 128 terms.

### Moment certificate

Put q=L t^(da)(1−t^d)^b. Its maximum absolute value on [0,1] is
|L| a^a b^b/(a+b)^(a+b), with 0^0=1. This follows by maximizing
u^a(1−u)^b for u=t^d. The checker requires this radius to be below one.
For weight W, integrate W(1−t^d) q^m on [0,1]. Substitution gives

```text
X = am + 1/d,  Y = bm + 1
J_m = Beta(X,Y)/d
H_m = sum_j W_j (Y)_j / (X+Y)_j
T_m = L^m J_m H_m
```

Here (X)_j is the product of j successive factors starting at X.
The beta integral recurrence follows by integration by parts with positive
arguments. J_0=1. The ratio J_(m+1)/J_m is
(X)_a (Y)_b / (X+Y)_(a+b). The checker tests the first term and clears
denominators in the recurrence. For step U/V and h=degree(W), the
result has degree at most max(deg U,deg V)+2h+a+b. One more exact point
than that degree proves the identity. V must have constant nonzero sign
on nonnegative indices. Replay never divides by H.

The geometric remainder is bounded by the sum of the absolute coefficients
of W times radius^N/(1−radius). Thus the sum integrates to W/(1−q).
The checker proves F,G positive by substitution t=y/(1+y) and sign checks.
It verifies the polynomial identity for the derivative of ln(F/G)/k
and the endpoint ratio F(1)G(0)/(G(1)F(0))=target^k.
The [catalog adapter](../../crates/verify/examples/v8_replay/source.rs)
also checks the start term, target and original step by polynomial identity.

### Reuse

Let S_d(z) sum z^m/(dm+1) from zero. For n starting at 1, the weighted
sum with factor z^n and denominator d(n−1)+1 is z S_d. Replacing the
reciprocal by its prefix sum gives z S_d/(1−z) by absolute convergence.
Shifting the denominator to dn+1 gives S_d−1. Splitting H_(2n) into
odd and even denominators gives the odd prefix plus H_n/2.
Replay checks cancellation of all constant terms and verifies the
remaining integer powers of positive rational logarithm arguments.

## Limits of the experiment

Both laws are standard logarithm expansions. The coefficient search and
the reverse generator use human-designed structures. The new parameters
are separate from the calibration points. All catalog rows were available
during development. There is no blind transfer result or priority claim.
The method does not handle arbitrary special functions or slow tails.
