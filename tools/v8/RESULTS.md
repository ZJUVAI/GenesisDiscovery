# V8 replay results

The counts refer to the [frozen catalog](../v7/auto_series/CATALOG.md).
The [replay rules](README.md) state the mathematical assumptions.

**42 of 155 rows** passed independent replay. Each row counts once.
The two methods can give separate proofs of the same row.

## Parameter laws

Coefficients start at degree zero. The parameters satisfy -1 < x < 1.
Each law sums c(x) z(x)^m / (dm+1) for m from zero to infinity.
An integer multiplier k changes the input target ln(y) to ln(y^k).

| d | c | z | A | B | Target | Input rows × k |
|---|---|---|---|---|---|---|
| 1 | 0, 1 | 0, 1 | 1 | 1, -1 | ln(A/B) | 13 × 1, 17 × 1, 19 × 2 |
| 2 | 0, 2 | 0, 0, 1 | 1, 1 | 1, -1 | ln(A/B) | 74 × 1, 75 × 1, 76 × 2, 77 × 2 |

## Catalog proofs

For a moment proof, the term with index m is the integral on [0,1] of
W(1−t^d) times [L t^(da) (1−t^d)^b]^m. The primitive after summation
is ln(F/G)/k. Each polynomial column lists coefficients in ascending order.

| Row | Target | Method | a,b,d | L | W | F | G | k |
|---|---|---|---|---|---|---|---|---|
| 1 | ln3 | moment | 1,1,1 | -4/3 | 2, -4/3 | 1 | 1, -2/3 | 1 |
| 3 | ln2 | moment | 1,1,1 | -1/2 | 1, -1/2 | 1 | 1, -1/2 | 1 |
| 5 | ln2 | moment | 1,1,1 | -9/4 | 3/2, -9/8 | 1 | 1, -3/4 | 2 |
| 13 | ln2 | both | 1,0,1 | 1/2 | 1/2 | 1 | 1, -1/2 | 1 |
| 14 | ln2 | reuse |  |  |  |  |  |  |
| 17 | ln3 | both | 1,0,1 | 2/3 | 2/3 | 1 | 1, -2/3 | 1 |
| 18 | ln3 | reuse |  |  |  |  |  |  |
| 19 | ln2 | both | 1,0,1 | 3/4 | 3/8 | 1 | 1, -3/4 | 2 |
| 20 | ln2 | reuse |  |  |  |  |  |  |
| 35 | ln3 | reuse |  |  |  |  |  |  |
| 36 | ln3 | reuse |  |  |  |  |  |  |
| 37 | ln2 | reuse |  |  |  |  |  |  |
| 39 | ln3 | reuse |  |  |  |  |  |  |
| 40 | ln2 | reuse |  |  |  |  |  |  |
| 43 | ln2 | reuse |  |  |  |  |  |  |
| 47 | ln3 | reuse |  |  |  |  |  |  |
| 53 | ln3 | reuse |  |  |  |  |  |  |
| 54 | ln2 | reuse |  |  |  |  |  |  |
| 55 | ln2 | reuse |  |  |  |  |  |  |
| 58 | ln3 | reuse |  |  |  |  |  |  |
| 59 | ln3 | reuse |  |  |  |  |  |  |
| 74 | ln3 | both | 1,0,2 | 1/4 | 1 | 1, 1/2 | 1, -1/2 | 1 |
| 75 | ln2 | both | 1,0,2 | 1/9 | 2/3 | 1, 1/3 | 1, -1/3 | 1 |
| 76 | ln3 | both | 1,0,2 | 16/25 | 4/5 | 1, 4/5 | 1, -4/5 | 2 |
| 77 | ln2 | both | 1,0,2 | 9/25 | 3/5 | 1, 3/5 | 1, -3/5 | 2 |
| 80 | ln2 | reuse |  |  |  |  |  |  |
| 90 | ln2 | reuse |  |  |  |  |  |  |
| 91 | ln3 | reuse |  |  |  |  |  |  |
| 97 | ln3 | reuse |  |  |  |  |  |  |
| 99 | ln3 | reuse |  |  |  |  |  |  |
| 100 | ln2 | reuse |  |  |  |  |  |  |
| 101 | ln3 | reuse |  |  |  |  |  |  |
| 102 | ln2 | moment | 1,2,1 | 1/2 | 1, -1, 1/2 | 1 | 1, -1/2 | 1 |
| 108 | ln2 | reuse |  |  |  |  |  |  |
| 109 | ln3 | moment | 1,1,2 | -1/12 | 4/3, -1/3 | 1, 1/2 | 1, -1/2 | 1 |
| 117 | ln3 | moment | 1,1,2 | 4/9 | 4/9, 8/9 | 1, 4/3, 2/3 | 1, -4/3, 2/3 | 2 |
| 118 | ln2 | reuse |  |  |  |  |  |  |
| 124 | ln2 | reuse |  |  |  |  |  |  |
| 126 | ln2 | moment | 1,1,2 | 1/16 | 9/16, 3/16 | 1, 3/4, 1/4 | 1, -3/4, 1/4 | 2 |
| 127 | ln2 | moment | 2,1,1 | -1/4 | 1, -3/4, 1/4 | 1 | 1, -1/2 | 1 |
| 128 | ln2 | moment | 2,1,1 | -27/16 | 3/2, -63/32, 27/32 | 1 | 1, -3/4 | 2 |
| 135 | ln2 | moment | 2,1,2 | -27/16 | -3/16, 0, 27/16 | 1, 3/2, 3/2 | 1, -3/2, 3/2 | 2 |

## Unresolved rows

Each row has one reason. The harmonic filter runs before the target filter.

- harmonic (38) — 15, 16, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 38, 41, 42, 44, 45, 46, 48, 49, 50, 51, 52, 56, 57, 60, 142, 144, 146, 147, 148, 149, 151, 152
- other target (57) — 2, 4, 6, 7, 8, 9, 10, 11, 12, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 73, 78, 79, 81, 83, 84, 85, 86, 87, 89, 92, 93, 94, 95, 98, 103, 104, 106, 110, 112, 116, 119, 120, 121, 125, 129, 131, 132, 133, 136, 137, 138, 140, 141, 143, 145, 150, 154
- weight sign (2) — 96, 114
- no witness (16) — 64, 69, 82, 88, 105, 107, 111, 113, 115, 122, 123, 130, 134, 139, 153, 155

## Generated examples

36 of 36 generated recurrences passed.
They are transformations of the two laws above. They do not enter the catalog count.
