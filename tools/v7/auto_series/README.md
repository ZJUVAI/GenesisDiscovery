# Automatic series search

[155 numerical candidates](CATALOG.md) · [Literature review](REVIEW.md) ·
[Proof of formula 135](PROOF_135.md) ·
[Derivation of three related sums](DERIVATION.md)

The [Rust generator](../../../crates/discover/src/bin/auto_series.rs) builds
expressions from factors. It has no formula catalog or benchmark input.
Its only adaptive input is a list of exponent vectors and rational arguments.
The Python tools use the standard library and the earlier rational bounds
in [ten_search/check.py](../ten_search/check.py). No result enters the Rust
proof library.

## Reproduce the experiment

Run from the repository root with Rust 1.100.1 and Python 3.12 on Linux.
Leave Python assertions enabled. The stages run in sequence. The largest
search uses 32 workers. The checker uses 24 workers.

```sh
bash tools/v7/auto_series/run.sh
python3 tools/v7/auto_series/test_series.py
S=crates/discover/src/bin/auto_series.rs
D=$(mktemp -d)
rustc --edition 2024 -O --test "$S" -o "$D/tests"
"$D/tests"
clippy-driver --edition 2024 --test -D warnings "$S" -o "$D/lint"
rustfmt --edition 2024 --check "$S"
python3 tools/v7/auto_series/catalog.py > "$D/CATALOG.md"
cmp "$D/CATALOG.md" tools/v7/auto_series/CATALOG.md
```

The script builds the standalone binary in a fresh results directory.
It checks all retained records against retained.jsonl. Results include
the raw proposals, interval matches, seeds and full reduction table.
The binary also works as the auto_series target of the discover crate.
Its arguments are cost, maximum denominator, coefficient bound, workers
and mode. Use the values in run.sh to reproduce the domains.

## Generation

- Multiply integer powers of the four normalized factors A, B, C and D
  in the catalog. The cost is |a| + 2(|b| + |c| + |d|) for exponents
  a through d. The maximum cost is 7. Negative exponents form reciprocals.
- Use signed reduced arguments with absolute value up to 3/4. Include
  reciprocal powers of 2 through 12 as specified in arguments().
- Mode 0 combines powers of n and harmonic numbers of orders 1 through 3
  at n, 2n, 3n and 6n. Generate primitive coefficient pairs and individual
  terms. For a linear polynomial with a constant, include the term at zero.
- Mode 1 generates reciprocal linear factors and their squares. Combine
  these with each other, powers of n or harmonic numbers.
- Mode 2 takes the 44 distinct pairs of nonconstant product and argument
  from the checked output. Recombine the atoms in triples with primitive
  coefficients. No target, relation or prior weight is passed to this step.

The screen uses a floating-point table of 18 constants and scaled rational
multiples. The odd parts of both numerator and denominator are at most 127.
The full limits are 8192 and 1024. The table restores factors of two after a
mantissa lookup. The screen can miss results due to cancellation, cutoffs,
or coefficient limits. A miss has no evidence level.

## Exact bounds and reduction

For d in {2,3,4,6}, the elementary ratios at step n are
(d(n-1)+c)/(dn) for c=1 and d-1. Use c=1 once when d=2.
Their products give A through D. For each elementary factor, step one
is at least 1/6. Every later step is at least (n-1)/n. Thus its reciprocal
product is at most 6n. All atoms are bounded by 6n for n at least one.

Let h count reciprocal factors with multiplicity. The absolute majorant
before the weight coefficients is (6n)^(h+1) |x|^n. The checker increases
the depth until the first omitted majorant is at most 10^(-digits)/10
and the following ratios are at most 9/10. It encloses the finite sum with
directed integer rounding. It includes errors in the reference constants.
The final test requires |q sum - p target| < 10^-500. The integer in
error_units_1e_525 gives an upper bound in units of 10^-525.
This is numerical evidence. The test cannot establish exact equality.

Records use the array [exponents, a, b, s, i, j, u, v, zero, target, p, q]
with optional [k,w] appended. The argument is a/b. The weight is u times
atom i plus v times atom j and optionally w times atom k. See catalog.py
for the atom map. The zero flag includes the term at zero.

The reducer expands shifted denominators into exact partial fractions.
It then removes identical normalized rows and uses rational elimination
on the formal sums and targets. This test does not cover changes of index,
summation by parts or general transformations of series. Retained rows
can still be related. The IDs are local to the archived experiment.
