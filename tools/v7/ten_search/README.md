# Ten-template search

[Read the formula catalog](CATALOG.md). This is a standalone experiment in the
V7 Python tools. It does not change the Rust verifier or the library of proofs.

## Reproduce the run

Use Python 3.12 and mpmath 1.3.0. Run these commands from this directory.
The search uses 28 worker processes. Only the search requires mpmath.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
D=$(mktemp -d)
python search.py > "$D/full.jsonl"
python check.py "$D/full.jsonl" > "$D/matches.jsonl"
cmp matches.jsonl "$D/matches.jsonl"
python test_search.py
python catalog.py > "$D/CATALOG.md"
cmp CATALOG.md "$D/CATALOG.md"
```

## Scope and results

| Template | Search unit | Units | Hits | Retained |
|---|---|---:|---:|---:|
| 1 | Weighted angle | 159879 | 4 | 4 |
| 2 | Weighted logarithm | 159984 | 6 | 6 |
| 3 | Inverse square series | 4234 | 1 | 1 |
| 4 | Inverse cube series | 4234 | 1 | 1 |
| 5 | Harmonic series with a power factor | 4234 | 1 | 1 |
| 6 | Second-order harmonic series with a power factor | 4234 | 1 | 1 |
| 7 | Central binomial series | 4234 | 3 | 3 |
| 8 | Inverse binomial series with inverse squares | 4234 | 5 | 5 |
| 9 | Inverse binomial series with inverse cubes | 4234 | 2 | 2 |
| 10 | Periodic block and target | 9180 | 20 | 11 |

Templates 1 and 2 use exact rational lookups. For each integer a from 2 to
10000, use weights i from 1 to 16. For angles require i <= a. Combine two
different denominators by addition or subtraction. The targets are pi/4 for
atan(1/a) and ln(2) for ln((a+1)/(a-1)). Count individual entries before pairing.

Templates 3 through 9 use both signs of reduced fractions up to 3/4 with
denominators up to 96. Include both signs of 2^-k for k from 6 to 20.
Template 10 uses widths 4, 6 and 8, bases ±2 through ±256 and powers 1 to 3.
Each power has two targets. The 38,818 series searches use PSLQ, an algorithm
that looks for integer coefficients in a linear relation. It uses 85 decimal
digits. The coefficient limits are 10000 and 4096 for the two search groups.
Each call can return at most one relation. A miss does not exclude a formula.

## Checks and limits

The checker uses integer and rational arithmetic. Each row records an upper
bound on the absolute residual of the input relation in units of 10^-535.
It accounts for rounding and the omitted terms. For example, the central
binomial coefficient is the largest of 2n+1 terms with sum 4^n. This bounds
each absolute term in templates 3 through 9 by 3 times (3/4)^n.
The checker uses 6 asin(1/2) for pi and the Euler transform of the alternating
series for zeta(3). The tests also change one coefficient per template.

For periodic sums, cancel a common factor in the denominator indices.
Then compare the first 48 normalized weights. Each reduced width divides 24.
The second group of 24 determines the geometric multiplier for all later groups.
This removes nine repetitions. Other transformations can relate retained rows.
Counts cover this run only. No literature search or proof replay was performed.
