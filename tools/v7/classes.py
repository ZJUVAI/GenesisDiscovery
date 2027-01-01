"""Exact equivalence witnesses for integer PCFs. No floating point comparisons."""

from fractions import Fraction as F
from itertools import chain
from math import gcd, lcm


def poly(a, n):
    x = 0
    for t in a:
        x = x * n + t
    return x


def primitive(m):
    m = [F(v) for v in m]
    scale = lcm(*(v.denominator for v in m))
    z = [int(v * scale) for v in m]
    g = gcd(*z)
    if not g or z[0] * z[3] == z[1] * z[2]:
        raise ValueError("singular transform")
    return tuple(x // (g if next(v for v in z if v) > 0 else -g) for x in z)


def tail_key(row, j, b0=None):
    name, a, b, m = row
    if len(a) > 4 or len(b) > 7 or not 0 <= j <= 40:
        raise ValueError("outside the checked degree or prefix limit")
    p, q, r, s = m
    for i in range(j):
        x, y = (b0 if i == 0 and b0 is not None else poly(a, i)), poly(b, i + 1)
        if not y:
            raise ValueError("terminated fraction")
        p, q, r, s = y * r, y * s, p - x * r, q - x * s
    # Descending coefficients. Past j, all A and B must have constant sign.
    for h in a, b:
        from math import comb

        shifted = [
            sum(
                c * comb(i, k) * (j + 1) ** (i - k)
                for i, c in enumerate(h[::-1])
                if i >= k
            )
            for k in range(len(h))
        ]
        if not shifted[0] or any(c * shifted[0] < 0 for c in shifted):
            raise ValueError("tail sign not certified")
    A = poly(a, j)
    matrix = primitive([p, q, A * r, A * s])
    # Cross products have degree <=12. Thirteen consecutive values suffice.
    ratios = tuple(
        F(poly(b, n), poly(a, n) * poly(a, n - 1)) for n in range(j + 1, j + 14)
    )
    return name, matrix, ratios


def partition(rows):
    rows = sorted(
        rows,
        key=lambda h: (
            len(h[1]) + len(h[2]),
            sum(abs(x) for x in chain(*h[1:])),
            str(h),
        ),
    )
    index = {}
    classes = []
    for row in rows:
        key = tail_key(row, 24)
        if key in index:
            c, j = index[key]
            classes[c]["members"].append(dict(row=row, offsets=[j, 24]))
        else:
            c = len(classes)
            classes.append(dict(row=row, members=[]))
            for j in range(12, 37):
                index[tail_key(row, j)] = (c, j)
    return classes
