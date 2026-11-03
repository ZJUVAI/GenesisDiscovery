"""Integer-relation search behind one interface (PSLQ)."""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

import mpmath
from mpmath import mpf


def find_relation(
    values: Sequence[mpf], dps: int, maxcoeff: int = 10_000, maxsteps: int = 20_000
) -> list[int] | None:
    """Find integers ``c`` with ``sum(c_i * v_i) = 0`` at ``dps`` digits, or ``None``.

    The tolerance is ``10**-(0.8*dps)`` so that a hit is far from noise.
    """
    if any(v == 0 for v in values):
        return None
    with mpmath.workdps(dps):
        try:
            rel = mpmath.pslq(
                list(values), tol=mpf(10) ** (-int(0.8 * dps)), maxcoeff=maxcoeff, maxsteps=maxsteps
            )
        except ValueError:  # a value is zero at this precision
            return None
    if rel is None or all(c == 0 for c in rel):
        return None
    return [int(c) for c in rel]


def _lll(basis: list[list[int]], delta: Fraction = Fraction(3, 4)) -> list[list[int]]:
    """Exact LLL reduction of integer row vectors (small dimensions only)."""
    b = [row[:] for row in basis]
    n = len(b)

    def dot(u: Sequence[int | Fraction], v: Sequence[int | Fraction]) -> Fraction:
        return Fraction(sum(x * y for x, y in zip(u, v, strict=True)))

    def gram_schmidt() -> tuple[list[list[Fraction]], list[list[Fraction]]]:
        bs: list[list[Fraction]] = []
        mu = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            v = [Fraction(x) for x in b[i]]
            for j in range(i):
                mu[i][j] = dot(b[i], bs[j]) / dot(bs[j], bs[j])
                v = [x - mu[i][j] * y for x, y in zip(v, bs[j], strict=True)]
            bs.append(v)
        return bs, mu

    bs, mu = gram_schmidt()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                b[k] = [x - q * y for x, y in zip(b[k], b[j], strict=True)]
                bs, mu = gram_schmidt()
        if dot(bs[k], bs[k]) >= (delta - mu[k][k - 1] ** 2) * dot(bs[k - 1], bs[k - 1]):
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            bs, mu = gram_schmidt()
            k = max(k - 1, 1)
    return b


def find_relation_lll(values: Sequence[mpf], dps: int, maxcoeff: int = 10_000) -> list[int] | None:
    """Integer relation by LLL lattice reduction (second finder; cross-checks PSLQ).

    Lattice rows are ``(e_i, round(10^k * v_i))``. Returns a reduced vector whose last
    coordinate is tiny (below ``10^-(0.8 dps)`` relative) and whose entries are bounded.
    """
    n = len(values)
    k = int(0.9 * dps)
    with mpmath.workdps(dps + 10):
        scaled = [int(mpmath.nint(v * mpf(10) ** k)) for v in values]
    rows = [[1 if i == j else 0 for j in range(n)] + [scaled[i]] for i in range(n)]
    tol = 10 ** (k - int(0.8 * dps))
    for row in _lll(rows):
        coeffs = row[:n]
        if any(coeffs) and abs(row[n]) <= tol and max(abs(c) for c in coeffs) <= maxcoeff:
            return coeffs
    return None
