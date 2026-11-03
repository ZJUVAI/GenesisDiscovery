"""Conservative matrix fields from conjugate polynomial pairs (arXiv 2303.09318, Sec. 4.1).

Two polynomials f, fbar in x, y are *conjugate* if
 1. f(x+1, y-1) - fbar(x, y-1) = f(x, y) - fbar(x+1, y)      (linear condition), and
 2. f*fbar has no mixed monomials x^i y^j with i, j > 0       (quadratic condition).
Then a(x, y) := f(x+1, y-1) - fbar(x, y-1) and b(x) := (f*fbar)(x, 0) define the rows
``y = m``: the continued fraction with numerators b(n) and denominators a(n, m).
The generator solves the linear condition exactly (nullspace over Q), enumerates small integer
combinations of the nullspace, and keeps those that satisfy the quadratic condition.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator
from fractions import Fraction
from math import comb, gcd

from sympy import Matrix

Poly2 = dict[tuple[int, int], int]  # {(i, j): coeff of x^i y^j}


def monomials(deg: int) -> list[tuple[int, int]]:
    return [(i, d - i) for d in range(deg + 1) for i in range(d + 1)]


def _shift(p: Poly2, dx: int, dy: int) -> Poly2:
    """Coefficients of p(x + dx, y + dy)."""
    out: Poly2 = {}
    for (i, j), c in p.items():
        for a in range(i + 1):
            for b in range(j + 1):
                k = (a, b)
                out[k] = out.get(k, 0) + c * comb(i, a) * comb(j, b) * dx ** (i - a) * dy ** (j - b)
    return {k: v for k, v in out.items() if v}


def _add(p: Poly2, q: Poly2, sign: int = 1) -> Poly2:
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, 0) + sign * v
    return {k: v for k, v in out.items() if v}


def _mul(p: Poly2, q: Poly2) -> Poly2:
    out: Poly2 = {}
    for (i, j), c in p.items():
        for (k, m), d in q.items():
            out[(i + k, j + m)] = out.get((i + k, j + m), 0) + c * d
    return {k: v for k, v in out.items() if v}


def linear_residual(f: Poly2, fb: Poly2) -> Poly2:
    """f(x+1,y-1) - fb(x,y-1) - f(x,y) + fb(x+1,y); zero iff the linear condition holds."""
    r = _add(_shift(f, 1, -1), _shift(fb, 0, -1), -1)
    r = _add(r, f, -1)
    return _add(r, _shift(fb, 1, 0))


def is_conjugate(f: Poly2, fb: Poly2) -> bool:
    if linear_residual(f, fb):
        return False
    prod = _mul(f, fb)
    return all(i == 0 or j == 0 for (i, j) in prod)


def nullspace_basis(deg: int) -> tuple[list[tuple[int, int]], list[list[int]]]:
    """Integer basis of all (f, fbar) of total degree <= deg satisfying the linear condition."""
    mons = monomials(deg)
    n = len(mons)
    cols: list[Poly2] = []
    for which in (0, 1):
        for mon in mons:
            unit: Poly2 = {mon: 1}
            zero: Poly2 = {}
            cols.append(linear_residual(unit, zero) if which == 0 else linear_residual(zero, unit))
    rows = sorted({k for c in cols for k in c})
    mat = Matrix([[c.get(r, 0) for c in cols] for r in rows]) if rows else Matrix.zeros(1, 2 * n)
    basis: list[list[int]] = []
    for v in mat.nullspace():
        den = 1
        for x in v:
            den = den * Fraction(int(x.q)).denominator // gcd(den, int(x.q))
        ints = [int(x * den) for x in v]
        g = 0
        for x in ints:
            g = gcd(g, abs(x))
        basis.append([x // g for x in ints] if g else ints)
    return mons, basis


def conjugate_pairs(
    deg: int, coeff_range: int = 2, max_pairs: int = 100_000
) -> Iterator[tuple[Poly2, Poly2]]:
    """Yield conjugate pairs built from small integer combinations of the nullspace."""
    mons, basis = nullspace_basis(deg)
    n = len(mons)
    if not basis:
        return
    seen: set[tuple[int, ...]] = set()
    count = 0
    for combo in itertools.product(range(-coeff_range, coeff_range + 1), repeat=len(basis)):
        if not any(combo):
            continue
        vec = [sum(c * b[i] for c, b in zip(combo, basis, strict=True)) for i in range(2 * n)]
        g = 0
        for x in vec:
            g = gcd(g, abs(x))
        if g == 0:
            continue
        key = tuple(x // g for x in vec)
        if key in seen:
            continue
        seen.add(key)
        f = {mons[i]: vec[i] for i in range(n) if vec[i]}
        fb = {mons[i]: vec[n + i] for i in range(n) if vec[n + i]}
        if f and fb and is_conjugate(f, fb):
            yield f, fb
            count += 1
            if count >= max_pairs:
                return


def peval2(p: Poly2, x: int, y: int) -> int:
    return sum(c * x**i * y**j for (i, j), c in p.items())


def row_polys(f: Poly2, fb: Poly2, m: int) -> tuple[list[int], list[int]]:
    """Univariate coefficient lists (low to high) of numerator b(n) and denominator a(n, m)."""
    prod = _mul(f, fb)
    b = [0] * (max([i for (i, j) in prod if j == 0], default=0) + 1)
    for (i, j), c in prod.items():
        if j == 0:
            b[i] += c
    a2 = _add(_shift(f, 1, -1), _shift(fb, 0, -1), -1)
    deg = max([i for (i, j) in a2], default=0)
    a = [0] * (deg + 1)
    for (i, j), c in a2.items():
        a[i] += c * m**j
    return b, a


def _reflect(p: Poly2, sx: int, sy: int) -> Poly2:
    """p(sx * x, sy * y)."""
    return {(i, j): c * sx**i * sy**j for (i, j), c in p.items() if c * sx**i * sy**j}


def symmetric_pairs(
    deg: int, sx: int = -1, sy: int = 1, coeff_range: int = 3, homogeneous: bool = False
) -> Iterator[tuple[Poly2, Poly2]]:
    """Conjugate pairs with fbar(x, y) = f(sx * x, sy * y), f of total degree <= deg.

    With ``homogeneous`` only monomials of total degree exactly ``deg`` are used (the nullspace
    is then tiny, so large coefficient ranges are cheap).
    """
    mons = [(i, deg - i) for i in range(deg + 1)] if homogeneous else monomials(deg)
    cols = []
    for mon in mons:
        f: Poly2 = {mon: 1}
        cols.append(linear_residual(f, _reflect(f, sx, sy)))
    rows = sorted({k for c in cols for k in c})
    if not rows:
        return
    mat = Matrix([[c.get(r, 0) for c in cols] for r in rows])
    basis: list[list[int]] = []
    for v in mat.nullspace():
        den = 1
        for x in v:
            den = den * int(x.q) // gcd(den, int(x.q))
        ints = [int(x * den) for x in v]
        g = 0
        for x in ints:
            g = gcd(g, abs(x))
        basis.append([x // g for x in ints])
    seen: set[tuple[int, ...]] = set()
    for combo in itertools.product(range(-coeff_range, coeff_range + 1), repeat=len(basis)):
        vec = [sum(c * b[i] for c, b in zip(combo, basis, strict=True)) for i in range(len(mons))]
        g = 0
        for x in vec:
            g = gcd(g, abs(x))
        if g == 0:
            continue
        key = tuple(x // g for x in vec)
        if key in seen:
            continue
        seen.add(key)
        f = {mons[i]: vec[i] for i in range(len(mons)) if vec[i]}
        fb = _reflect(f, sx, sy)
        if is_conjugate(f, fb):
            yield f, fb


def matrices(f: Poly2, fb: Poly2) -> tuple[list[int], Poly2, Poly2]:
    """Return ``(b, a2, ...)`` pieces: univariate b(x) coefficients, a(x,y), and f*fbar."""
    prod = _mul(f, fb)
    b, _ = row_polys(f, fb, 0)
    a2 = _add(_shift(f, 1, -1), _shift(fb, 0, -1), -1)
    return b, a2, prod


def mx(f: Poly2, fb: Poly2, x: int, y: int) -> list[list[int]]:
    b, a2, _ = matrices(f, fb)
    bx = sum(c * x**i for i, c in enumerate(b))
    return [[0, bx], [1, peval2(a2, x, y)]]


def my(f: Poly2, fb: Poly2, x: int, y: int) -> list[list[int]]:
    b, _, _ = matrices(f, fb)
    bx = sum(c * x**i for i, c in enumerate(b))
    return [[peval2(fb, x, y), bx], [1, peval2(f, x, y)]]


def mat_mul(p: list[list[int]], q: list[list[int]]) -> list[list[int]]:
    return [
        [p[0][0] * q[0][0] + p[0][1] * q[1][0], p[0][0] * q[0][1] + p[0][1] * q[1][1]],
        [p[1][0] * q[0][0] + p[1][1] * q[1][0], p[1][0] * q[0][1] + p[1][1] * q[1][1]],
    ]


def is_conservative_at(f: Poly2, fb: Poly2, x: int, y: int) -> bool:
    """MX(x,y) MY(x+1,y) == MY(x,y) MX(x,y+1) at one point."""
    return mat_mul(mx(f, fb, x, y), my(f, fb, x + 1, y)) == mat_mul(
        my(f, fb, x, y), mx(f, fb, x, y + 1)
    )


def diagonal_value(f: Poly2, fb: Poly2, s: int, t: int, depth: int) -> float | None:
    """Limit of S[0][1]/S[1][1] along the staircase path from (s, t); float, renormalized.

    Step k multiplies by MX(k+s, k+t) * MY(k+s+1, k+t). Used only to find candidates.
    """
    b, a2, _ = matrices(f, fb)
    s_mat = [[1.0, 0.0], [0.0, 1.0]]
    for k in range(1, depth + 1):
        x, y = k + s, k + t
        bx = float(sum(c * x**i for i, c in enumerate(b)))
        bx1 = float(sum(c * (x + 1) ** i for i, c in enumerate(b)))
        m_x = [[0.0, bx], [1.0, float(peval2(a2, x, y))]]
        m_y = [[float(peval2(fb, x + 1, y)), bx1], [1.0, float(peval2(f, x + 1, y))]]
        prod = [[0.0, 0.0], [0.0, 0.0]]
        for a_ in range(2):
            for b_ in range(2):
                prod[a_][b_] = sum(
                    s_mat[a_][c_] * sum(m_x[c_][d_] * m_y[d_][b_] for d_ in range(2))
                    for c_ in range(2)
                )
        scale = max(abs(v) for row in prod for v in row)
        if scale == 0 or scale != scale or scale == float("inf"):
            return None
        s_mat = [[v / scale for v in row] for row in prod]
    if s_mat[1][1] == 0:
        return None
    return s_mat[0][1] / s_mat[1][1]


def homogeneous_pairs(deg: int, coeff_range: int = 8) -> Iterator[tuple[Poly2, Poly2]]:
    """Conjugate pairs where f and fbar are independent homogeneous polynomials of degree ``deg``.

    The joint linear condition has a 4-dimensional solution space for every degree, so large
    coefficient ranges are cheap.
    """
    mons = [(i, deg - i) for i in range(deg + 1)]
    cols: list[Poly2] = []
    for which in (0, 1):
        for m in mons:
            unit: Poly2 = {m: 1}
            cols.append(linear_residual(unit, {}) if which == 0 else linear_residual({}, unit))
    rows = sorted({k for c in cols for k in c})
    mat = Matrix([[c.get(r, 0) for c in cols] for r in rows])
    basis: list[list[int]] = []
    for v in mat.nullspace():
        den = 1
        for x in v:
            den = den * int(x.q) // gcd(den, int(x.q))
        ints = [int(x * den) for x in v]
        g = 0
        for x in ints:
            g = gcd(g, abs(x))
        basis.append([x // g for x in ints])
    n = len(mons)
    seen: set[tuple[int, ...]] = set()
    for combo in itertools.product(range(-coeff_range, coeff_range + 1), repeat=len(basis)):
        vec = [sum(c * b[i] for c, b in zip(combo, basis, strict=True)) for i in range(2 * n)]
        g = 0
        for x in vec:
            g = gcd(g, abs(x))
        if g == 0:
            continue
        key = tuple(x // g for x in vec)
        if key in seen:
            continue
        seen.add(key)
        f = {mons[i]: vec[i] for i in range(n) if vec[i]}
        fb = {mons[i]: vec[n + i] for i in range(n) if vec[n + i]}
        if f and fb and is_conjugate(f, fb):
            yield f, fb
