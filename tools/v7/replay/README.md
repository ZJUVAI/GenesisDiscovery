# V7 independent replay

Use the original [experiment instructions](../README.md) for the official baseline.
Keep the prior results directory read-only. In the portable distribution run
`bash check.sh` from its root with a Rust 2024 toolchain. This builds the two
search tools and the verifier offline from vendored crates. It runs the negative
tests and compares both result streams byte for byte. The reduced manifests
omit unrelated workspace and test dependencies. The full workspace source and
the previous evidence archive are under `original/`. Python, Linux Landlock,
Valgrind, system libraries and the external official repository are only needed
for the corresponding experiments. The official checkout has no redistribution
license in the recorded tree. Obtain the pinned version as in the original guide.

From the full workspace use a fresh run directory. Use the pinned Python environment
from the original instructions for SymPy. The first two commands after the build
can also use the committed inputs in `crates/verify/tests/v7/` without Python.

```sh
set -eu
export CARGO_BUILD_JOBS=8 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
PREV=$PWD/results/discovery/v7
D=$PWD/results/discovery/v7-repeat-proof
mkdir "$D"
cargo build --release -p verify --example v7_replay
python3 tools/v7/replay/generate.py "$PREV" "$D/complete"
target/release/examples/v7_replay "$D/complete/"{claims,proof}.json >"$D/complete/replayed.jsonl"
cargo test --release -p verify --test v7
bash tools/v7/replay/freeze.sh "$D/grid"
cp "$D/grid/out.jsonl" "$D/grid/replayed.jsonl"
python3 -B tools/v7/replay/isolated.py "$D/grid" >"$D/grid/isolated.jsonl" 2>"$D/grid/isolated.log"
cmp "$D/grid/"{raw,isolated}.jsonl
python3 tools/v7/replay/decimal_check.py "$D/grid/bank.json" >"$D/grid/decimal.jsonl"
python3 tools/v7/replay/catalog.py "$PREV" "$D" >"$D/catalog.jsonl"
cargo build --release -p discover --bin v7
(time timeout 77.059 taskset -c 12 python3 -B tools/v7/blind.py "$D/stretch" --workers 1 --modes d1 d2 cubic wide sextic slope --cases e pi zeta3) >"$D/stretch.log" 2>&1
mkdir -p "$D/profiles"
bash tools/v7/replay/profile.sh "$PREV/one/v7" "$D/profiles/main"
python3 tools/v7/replay/flame.py "$D/profiles/call" >"$D/profiles/top.log"
```

## Trust boundary

A claim comes from an external array in the format of [the proof ledger](../PROOFS.md).
An independent program checks the proof against that array. A nonzero determinant
is mandatory. Empty anchor sets leave all claims unknown, even with valid tail
enclosures and cycles. Any malformed proof rejects the batch. The checker also
accepts the earlier batches without the new sum and quadratic sections.
No arithmetic in the verifier uses floating point or a table of PCF answers.
The exact checks run in `verify::pcf::equality`. The L0 ordered-field DAG
and its axioms are unchanged.

The evidence level `proved` is relative to the PCF analysis rules below.
These are additional trusted mathematical lemmas in Rust. Their proofs are
given here and in the ledger. They have not been formalized down to L0 or
checked by a third party. The verifier checks every input-dependent algebraic
hypothesis. It relies on the fundamental theorem of calculus, integration by
parts, absolutely convergent sums, the indicated special-function identities,
ordinary differential equation uniqueness, and the following limit arguments.
No equality for a named PCF is an axiom. The previous numerical archive keeps
its original levels.

## Moment rule

Write A=tn+d and B=cn²+kn+r. The witness supplies rational functions
φ,w,H,J,f of degree at most four and ε in {−1,0,1}. Put
m(n)=∫₀¹φⁿ w exp(εx) dx. The substitution x=z/(1+z) and nonnegative
coefficients after multiplication by (1+z)^8 prove the signs on the interval.
Strict endpoint signs exclude poles. In particular m(0)>0 and 0≤φ≤R.
The checker compares the coefficients of n, 1 and 1/(n+1) in

    (φⁿ (H+J/(n+1)) exp(εx))'
      = φ^(n−1) exp(εx) w [n − A(n)φ − B(n+1)φ²/(n+1)].

After clearing denominators their degrees are at most 28. The 33 rational
evaluation points imply exact identities. For n=0 cancel the formal factor φ
before evaluating at its zeros. The checked endpoint conditions remove the flux
for every n≥1. With y(n)=m(n)/n! this gives y(n−1)=A(n)y(n)+B(n+1)y(n+1).
The n=0 flux gives L=d m(0)+B(1)m(1)=(H+J)(0)−exp(ε)(H+J)(1).
The primitive test writes w=f'+εf plus zero, β/(1+x²), or β(log(u/v))'.
The positive linear factors u,v give an endpoint ratio 2^j. Thus m(0) and L
have checked linear forms in e, π or ln 2 after a common scaling.

For the continuants the absolute error numerator |P(n)m(0)−Q(n)L| equals
|B(1)…B(n+1)| y(n+1). The induction cone λ(n+b), b=0 or 1, starts at Q(1).
It gives Q(n)≥λⁿ n!. The upper bound after division by Q(n)m(0) has successive
ratio tending to |c|R/λ<1. A zero product gives zero error directly. Hence
F=L/m(0). The second cone was necessary for 27 slow grid cases.

## Rational summation rule

The four kernels use products R(N,t), from j=1 to N, with an empty product at zero.
The integer lattice starts at 1 and the half lattice at 1/2, both with step one.

| Kernel | R(N,t) | Summand | Scale γ(N) |
|---|---|---|---|
| Integer | t⁻² ∏ j(j−t)/(t+j)² | R | 1 |
| IntegerDerivative | t⁻² ∏ ((t−j)/(t+j))² | −R'/2 | 1 |
| Half | t⁻³ ∏ (t+j−1/2)/(t+j)³ | R | 2^N(N!)² |
| HalfDerivative | t⁻² ∏ ((t+(j−1)/2)/(t+j))² | −R'/2 | 1 |

Set S(N)=γ(N) times the lattice sum. It starts at mζ(p), where p=2 for
Integer and 3 otherwise, and m=1 or 7 on the two lattices. At N=1 the
respective rational functions, with u=t+1, are

    1/t² + 2/u² + 3/u − 3/t
    1/t² + 4/u² + 4/u − 4/t
    (1/t³ + 1/u³ − 1/t² + 1/u²)/2
    1/u².

Summation gives S(1)=A(0)S(0)−D for (A(0),D) equal respectively to
(3,5), (5,6), (2,12), (1,8). The checker verifies the supplied polynomial
flux using exact quotients in N and t. The cleared identity has degree less
than 32 in each variable, even with separate denominators for the two fluxes
and two successive steps. The 33 by 33 grid avoids poles. Restore R before
differentiating or substituting at a zero. At the lower endpoint the flux
has a zero, double for the differentiated cases. At infinity the direct flux
decays and the differentiated flux tends to zero after differentiation.
The degree cap in t is two except for Half. Summing gives

    (N+1)^p S(N+1) = A(N)S(N) + b N^p S(N−1),  B(n)=b n^(2p).

Each integer product factor has modulus at most one. Each differentiated
squared factor is bounded in derivative by 4/t, including at zeros. Half
has product bounded by 1/(N!)². The resulting growth is O(N+1), or O(2^N)
for Half. The checker proves a strict advantage for U(N)=P(N−1)/(N!)^p
by checking the second ratio and the polynomial induction from N=2.
With V defined from Q, S=mζ(p)U−D V. Division gives F=D/(mζ(p)).
The telescopers for the half lattices come from [Singh](../PROOFS.md).
The other two follow by solving the cleared polynomial coefficient equations.

## Quadratic rules

Normalize continuants as above with p=2 and put h(n)=−B(n)/n².
The generating functions of U and V satisfy Ly=0 and Ly=1. Summing the
recurrence gives D y'' + E y' + G y, with D,E,G computed in the verifier.
The sign tests give positive nondecreasing U and increasing V/U. The nearest
nonzero singular point bounds the disk of convergence. If the generating
function of U diverges there, positive weighted averaging gives the same
ratio limit as the coefficients, including the possibility of an infinite
limit. This follows by separating any fixed finite prefix from the tail.

For Log the checker factors the operator as
(1−t)[t(1−at)y''+(1−5at/2)y'−ay/2]. The regular solution for U is
(1−at)^(-1/2). Division gives the integral in the ledger with 2 replaced by a.
Set u=(1−√(1−at))/(1+√(1−at)). The integrand becomes
[2 log(1+u)−log(1+(2−4/a)u+u²)] du/u on [0,1]. The checked quadratic
is 1+u+u² or 1+u². Expanding the logarithms gives ζ(2)/3 or 3ζ(2)/4.
For Elliptic the two polynomial pullbacks and the self-adjoint operator are
checked before using the [Wronskian argument](../PROOFS.md#two-generating-functions).
The trusted function lemma uses the Euler integral of the Gauss function
with both upper parameters 1/2 and lower parameter 1. Its logarithmic
coefficient at 1 follows by isolating the endpoint singularity.

For Binomial put x=k+δ and
W(N,k)=[N!/(∏_{j=1}^k(j+δ) ∏_{j=1}^{N−k}(j−δ))]³.
The supplied polynomial g satisfies the cleared identity in the code for
all N,x by degree and ten exact points in each variable. Multiply by
W/(N³(N−1)). The right side telescopes via W(k+1)/W(k)=((N−x)/(x+1))³.
The boundary terms and the terms beyond the shortened rows vanish modulo
δ³. The constant and quadratic coefficients of the sum over k=0,…,N
therefore obey the normalized recurrence. Their first pairs are (1,2)
and (0,12). At δ=0 the normalized quadratic coefficient per term is

    3/2 (H₂(k)+H₂(N−k)) + 9/2 (H₁(k)−H₁(N−k))²,

where H_s is the partial sum of j^(-s). The weights are binomial cubes.
Outside |k−N/2|≤N^(2/3) they have exponentially small total relative weight
by the binomial tail bound and the central term ≥2^N/(N+1). The displayed
quantity grows at most as log²(N+2) and tends uniformly to 3ζ(2) inside.
Thus 12 V/U tends to 3ζ(2). This proof uses no Franel PCF equality as input.

## Transport

See [the full matrix argument](../PROOFS.md#convergence-and-transport).
Rescaling also checks the exact normalized polynomial and the boundary
target. Every graph edge has geometric enclosures at both ends. The
prefix identity and the nonsingular polynomial matrix preserve exponential
approach to the limiting projective line, since their condition numbers
grow at most polynomially. A nonzero determinant of each target map and
finite convergence at both ends exclude a pole in the transferred result.

## Reference groups and scope

The separate grid uses [DLMF 4.39.3](https://dlmf.nist.gov/4.39.E3).
For k=1,…,30 take z=s/d=(2^k−1)/(2^k+1). Thus 0<z<1 and atanh(z)=k ln(2)/2.
After scaling, A(n)=d(2n+1), B(n)=−s²n², F=2s/(k ln 2). This is one
published family with 30 different exponential rates. It is independent of
the integral witness used for replay. Five more groups for the other five
targets come from the sources in `catalog.jsonl`. Each entry identifies the
batch, row, source, substitution and result. The relation used here preserves
the named target, permits polynomial gauges, scalar factors, finite shifts and
nonsingular boundary maps, and does not identify contractions of the index.

For independence put r(n)=Q(n)/(n Q(n−1)). The second cone gives r(n)≥d(1+1/n).
The recursion tends to r↦2d−s²/r, a contraction on [d,∞) with constant
s²/d²<1. Its perturbation is O(1/n). Therefore r(n) tends to
d+√(d²−s²). The n-th root of |det T(n)|/‖T(n)‖² tends to
s²/(d+√(d²−s²))², strictly increasing in s/d. Indeed ‖T(n)‖ is comparable
to |Q(n)| by convergence and the cone. The determinant formula gives the
ratio. Scalar factors cancel. Polynomial gauges and their inverses can change
this quotient by at most polynomial factors, which disappear under the root.

The search tests coprime pairs in neighborhoods of integer powers with bases
2 through 10. It estimates the integer log ratio, then tests the exact
integer relation. The binary reads no reference rows. This is a search guided
by the literature with a known functional form. The original sealed grid ran
in an empty directory. The independent Landlock repeat denied reads of the
bank, generator, results and benchmarks and reproduced identical bytes.
The current freeze script uses Landlock from the start. This repeat is a
regression run. The initial freeze used a symbolic budget, without a numerical
depth bound. Do not combine it with the earlier domain recall.
The later independent decimal run used 155 working digits and backward
evaluation at 72(1+floor(√(2^k))) levels. The two controls are old cases.
All 28 additional parameter groups were found, with no extra row. The grid
covers 30/35 of the combined reference set. No other constant is in its domain.
The first frozen checker rejected 27 proofs. Its executable, manifest and
per-case rejection log are retained. The corrected induction proof passes
the same sealed data. No assertion of priority follows.

## Profiles and comparison

For additional flame graphs run `bash tools/v7/replay/compare.sh "$RM" "$D/profiles"`
with the official Python environment. The profiled e outputs match after
parsing. The Python graph uses a 1 ms process CPU timer and the current main
thread stack. It can miss C code and includes imports. The Rust graphs use
Callgrind instruction counts with 16 callers. The widths have different units.
The largest exclusive Python e sample group was random-number selection
(153 samples). The scalar Rust e run spent 58,704,088 simulated instructions
in big-integer scalar multiplication. The timed Rust π binary spent
1,739,658,718 of 2,529,502,484 instructions in the search closure.
The native π run took 0.450 s and Cachegrind took 14.937 s. Native stage
timers account for 0.442528 s of this run. The 0.007472 s remainder includes
startup and output. Instrumented times do not enter the speed comparison.

| D1 | Cachegrind D1 misses | Heap allocations | Bytes allocated |
|---|---:|---:|---:|
| e | 59,285 | 90,931 | 32,117,812 |
| π | 24,588,600 | 199,597 | 199,062,414 |
| ζ(3) | 2,934,850 | 2,011,053 | 198,962,896 |

Linux denied both cycles and task-clock at perf_event_paranoid=4. No setting
was changed. Cache data are simulated. Memcheck reported no definite losses
or memory errors. It classified 288 bytes per process as possibly lost.
All three instrumented outputs match the corresponding native outputs.
The experiments do not provide hardware counters or separate times for every
substage. The original timed executable is required for the exact profile.

The 77.059 s single-core budget uses CPU 12 and the same three targets as
the official comparison. The first extension used 36.843 s. The second
used 42.205 s from a clean directory. The first 12 result files match the
prior quality run byte for byte. The new sextic domain has
A=(2n+1)(u n(n+1)+v) and B=n⁴(c n²+d) for u=1…40, v=−12…12,
c=−32…32 and d=−8…8. The five hits are all ζ(3) instances of IDs
60, 61 and 62 up to sign and scale. The final domain takes A=tn+d,
B=cn²+kn with t=14…52, d=0…16, c=−32…32, k=−24…24. It returned
no hits. Both use the primitive Möbius box of radius 20. No improvement
in the best depths or in group count over the previous Rust run was found.
