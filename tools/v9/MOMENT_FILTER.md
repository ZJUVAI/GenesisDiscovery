# Reject impossible beta integral shapes before fitting a proof

The [filter](../../crates/discover/src/generalize/moment_filter.rs) uses
the ratio of consecutive terms. It applies to both geometric and inverse
square root expansions. The earlier ranking method scans rational roots
in a finite window. A missing root can affect that ranking. The new test
does not have to find the roots.

## Necessary conditions

For the shape (a,b,d) let t=a+b, X=am+1/d, Y=bm+1, S=X+Y.
Write (r)ⱼ for the product of j consecutive numbers starting at r.
A polynomial weight in the integral gives a term of the form

    T(m) = scale^m B(X,Y)/d · H(m) · C(m)
    H(m) = sum of wⱼ (Y)ⱼ/(S)ⱼ over j=0,…,k.

Here B is the beta integral. C(m) is one for a geometric expansion
and binom(2m,m)/4^m for an inverse square root. The verifier permits
k = min(5, floor(12/d)). Thus P(m) = H(m)(S)ₖ is a polynomial of
degree h at most k. A nonzero first term guarantees P(0) is nonzero.

The leading coefficient ratio of the input polynomials U and V gives
the limit L of T(m+1)/T(m). The next coefficient of U/V divided by L
is the difference E between the two next-to-leading coefficients after
making U and V monic. The beta term contributes −1/2 if a,b are both
positive, −1/d if a=0 and −1 if b=0. This follows by adding the
offsets of the linear factors in (X)ₐ (Y)ᵦ / (S)ₜ. C contributes
zero or −1/2. H contributes h−k. This determines h. A fractional
value or a value outside [0,k] excludes the shape.

The second test reconstructs P(m)/P(0) for m=0 through 8. For each
step multiply the previous value by

    U(m) / (V(m)L) · a^a b^b / t^t · (S+k)ₜ / [(X)ₐ (Y)ᵦ]
    · C(m)/C(m+1).

Use 0^0 = 1. The computation clears a common denominator and uses
integer differences. The differences of order h+1 must all vanish.
The calculation never divides by a term value. If the input ratio is
undefined the filter leaves the case to the usual solver. Each enabled
expansion gets its own test. A surviving shape still needs a complete
proof and independent replay.

## Measurements

The [catalog trial](moment_filter.json) used all 75 public direct search
inputs. Each method ran five times with rotating starting positions.
Each process had access only to the supplied statements and the files
needed to run the executable. CPU time includes startup, search, output
handling and separate replay against the public source. Preparation of
the common input was outside the timing. Each run allowed 100 shapes
per goal, enough for the full list. The solver stops at the first proof.

| Method | Attempts | Proved | Median CPU, ms |
|---|---:|---:|---:|
| Fixed order | 2,962 | 41 | 3,919.95 |
| Root ranking | 2,511 | 41 | 3,575.70 |
| Degree test | 877 | 41 | 1,499.10 |
| Degree and differences | 53 | 41 | 275.77 |
| Both tests and root ranking | 53 | 41 | 352.71 |

The fixed order took 14.21 times as much CPU as the difference filter.
Root ranking took 12.97 times as much. All five methods returned the
same saved witnesses. These gains apply to one phase of the catalog
build. The tests use no learned history. They measure the effect of an
algorithm change. They do not establish the V9 target for proof reuse.

The [second trial](moment_transfer.json) used the previously released
20 diagnostic cases. At one attempt per goal both the difference filter
and root ranking solved 18. At 24 and 100 both solved 20 in 22 attempts.
Fixed order needed 1,206 attempts at full coverage. Each timing on this
set is a single observation. It gives no reliable speed ratio. Each
record contains the solved count, attempt count and CPU nanoseconds.
This public regression set shares a construction with earlier examples.

## Reproduction

Use fresh output directories. The public diagnostic input has a fixed
digest. No search process can read it directly.

```sh
cargo build --release --offline -p discover --bin v9 -p verify --example v8_replay
python tools/v9/moment_filter.py results/v9/new-filter
python tools/v9/moment_transfer.py results/v9/new-diagnostic
cargo test --workspace --offline --lib moment_filter
```

## Integration

The catalog uses the pruned policy in the first search. It discards
disabled expansions before applying a budget. The angle refinement
runs the same filter with only the geometric expansion enabled.
The diagnostic modes above retain their original budget convention
for reproducibility. In particular the two one-attempt failures tried
a shape that the diagnostic solver disables. The diagnostic results
were not used for a new transfer score.

The Rust tests generate 371 monomial moments by shifting the second
beta argument directly. All retained their source shape. Additional
tests cover the inverse square root, a distant common factor and an
undefined input ratio. A fresh catalog run reproduced the complete
proof bundle and the row index byte for byte.
