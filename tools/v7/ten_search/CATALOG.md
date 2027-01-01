# Ten templates and 35 numerical matches

All 44 candidates passed a numerical check. Nine repeat other sums after regrouping.
Each ≈ means the absolute difference is below 10^-500. Exact equality and priority remain open in this experiment.

Use radians for atan. ln2 and ln3 mean the natural logs of 2 and 3.
zeta3 is the sum of 1/n^3 for n from 1 to infinity.
H(n) adds 1/k for k from 1 to n. J(n) adds 1/k^2 over the same range.
C(n) = (2n)! / (n!)^2. Its first values from n = 1 are 2, 6, 20, 70.
A space between factors means multiplication. The symbol ^ means a power.
The numbers in brackets identify rows in matches.jsonl.

## 1. Pairs of angles

```text
[26] pi/4 ≈ atan(1/2) + atan(1/3)
[27] pi/4 ≈ 2 atan(1/3) + atan(1/7)
[28] pi/4 ≈ 2 atan(1/2) - atan(1/7)
[29] pi/4 ≈ 4 atan(1/5) - atan(1/239)
```

## 2. Pairs of logarithms

```text
[30] ln2 ≈ ln(3) - ln(3/2)
[31] ln2 ≈ ln(3/2) + ln(4/3)
[32] ln2 ≈ ln(5/3) + ln(6/5)
[33] ln2 ≈ 2 ln(4/3) + ln(9/8)
[34] ln2 ≈ 2 ln(3/2) - ln(9/8)
[35] ln2 ≈ 2 ln(7/5) + ln(50/49)
```

## 3. Inverse squares

For each x, add the following term for n = 1, 2, 3, ... to get S.

    x^n / n^2

```text
[1] x = 1/2    S ≈ 1/12 pi^2 - 1/2 ln2^2
```

## 4. Inverse cubes

For each x, add the following term for n = 1, 2, 3, ... to get S.

    x^n / n^3

```text
[2] x = 1/2    S ≈ 7/8 zeta3 - 1/12 pi^2 ln2 + 1/6 ln2^3
```

## 5. Harmonic numbers

For each x, add the following term for n = 1, 2, 3, ... to get S.

    H(n) x^n / n

```text
[3] x = 1/2    S ≈ 1/12 pi^2
```

## 6. Second-order harmonic numbers

For each x, add the following term for n = 1, 2, 3, ... to get S.

    J(n) x^n / n

```text
[4] x = 1/2    S ≈ 5/8 zeta3
```

## 7. Central binomial coefficients

For each x, add the following term for n = 1, 2, 3, ... to get S.

    C(n) (x/4)^n / n

```text
[5] x = 32/81    S ≈ -6 ln2 + 4 ln3
[6] x = -9/16    S ≈ 6 ln2 - 4 ln3
[7] x = 3/4    S ≈ 4 ln2 - 2 ln3
```

## 8. Inverse binomial squares

For each x, add the following term for n = 1, 2, 3, ... to get S.

    (4x)^n / (n^2 C(n))

```text
[8] x = -1/8    S ≈ -1/2 ln2^2
[9] x = 1/4    S ≈ 1/18 pi^2
[10] x = 1/2    S ≈ 1/8 pi^2
[11] x = -9/16    S ≈ -2 ln2^2
[12] x = 3/4    S ≈ 2/9 pi^2
```

## 9. Inverse binomial cubes

For each x, add the following term for n = 1, 2, 3, ... to get S.

    (4x)^n / (n^3 C(n))

```text
[13] x = -1/8    S ≈ -1/4 zeta3 + 1/6 ln2^3
[14] x = -1/4    S ≈ -2/5 zeta3
```

## 10. Periodic blocks

Add blocks for n = 0, 1, 2, ... . In each block, divide weight j by (w n + j)^p for j = 1 through w. Add those values and divide by b^n.

```text
[15] ln2 ≈ sum of blocks with w=4, b=4, p=1
    weights = 0, 1, 0, 1/2
[16] pi ≈ sum of blocks with w=4, b=-4, p=1
    weights = 2, 2, 1, 0
[17] ln2 ≈ sum of blocks with w=4, b=-4, p=1
    weights = 1, 0, -1/2, -1/2
[18] ln2 ≈ sum of blocks with w=4, b=81, p=1
    weights = 2/3, 0, 2/27, 0
[19] ln2 ≈ sum of blocks with w=6, b=-8, p=1
    weights = 0, 2, 0, -1, 0, -1/4
[20] ln2 ≈ sum of blocks with w=6, b=-27, p=1
    weights = 1, 0, -2/3, -1/3, 0, 0
[21] pi ≈ sum of blocks with w=8, b=16, p=1
    weights = 4, 0, 0, -2, -1, -1, 0, 0
[22] pi^2 ≈ sum of blocks with w=6, b=64, p=2
    weights = 18, -27, -9, -27/4, 9/8, 0
[23] ln2^2 ≈ sum of blocks with w=6, b=64, p=2
    weights = 2, -5, -7/4, -5/4, 1/8, -1/32
[24] pi^2 ≈ sum of blocks with w=8, b=16, p=2
    weights = 16, -16, -8, -16, -4, -4, 2, 0
[25] ln2^2 ≈ sum of blocks with w=8, b=16, p=2
    weights = 8/3, -20/3, -4/3, -14/3, -2/3, -5/3, 1/3, -1/2
```

