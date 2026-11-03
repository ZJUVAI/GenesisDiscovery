"""Polynomial continued fractions (PCFs).

x = a(1) / (b(1) + a(2) / (b(2) + a(3) / (b(3) + ...)))

``a`` and ``b`` are integer polynomials, stored as coefficient tuples, lowest degree first.
The constant ``b(0)`` is not used: an integer shift of ``x`` is a Moebius map, which the
relation search already covers.
"""

from __future__ import annotations

import math
from fractions import Fraction
from math import gcd

import mpmath
from mpmath import mpf

Poly = tuple[int, ...]


def peval(p: Poly, n: int) -> int:
    r = 0
    for c in reversed(p):
        r = r * n + c
    return r


def convergents(a: Poly, b: Poly, checkpoints: tuple[int, ...]) -> dict[int, tuple[int, int]]:
    """Exact convergents ``p_N / q_N`` at the given depths ``N``."""
    out: dict[int, tuple[int, int]] = {}
    p1, p0 = 1, 0  # p_{-1}, p_0
    q1, q0 = 0, 1
    last = max(checkpoints)
    wanted = set(checkpoints)
    for n in range(1, last + 1):
        an, bn = peval(a, n), peval(b, n)
        p1, p0 = p0, bn * p0 + an * p1
        q1, q0 = q0, bn * q0 + an * q1
        if n in wanted:
            out[n] = (p0, q0)
    return out


def has_zero_term(a: Poly, depth: int, start: int = 1) -> bool:
    """True if ``a(n) = 0`` for some ``1 <= n <= depth`` (the fraction would stop)."""
    return any(peval(a, n) == 0 for n in range(start, depth + 1))


def agreement(c1: tuple[int, int], c2: tuple[int, int]) -> float:
    """Decimal digits on which two convergents agree."""
    (p1, q1), (p2, q2) = c1, c2
    num = abs(p1 * q2 - p2 * q1)
    if q1 == 0 or q2 == 0:
        return 0.0
    if num == 0:
        return math.inf
    return math.log10(abs(q1)) + math.log10(abs(q2)) - math.log10(num)


def value(a: Poly, b: Poly, dps: int, max_depth: int = 12_000) -> tuple[mpf, int] | None:
    """Estimate ``x`` with depth and adjacent-depth checks; no general error bound."""
    if dps < 1 or max_depth < 64:
        raise ValueError("invalid precision or depth")
    if has_zero_term(a, max_depth):
        raise ArithmeticError("terminating_numerator")
    depth = 64
    while True:
        cs = convergents(a, b, (depth // 2, depth - 1, depth))
        (p1, q1), (p, q) = cs[depth // 2], cs[depth]
        pa, qa = cs[depth - 1]
        if q1 == 0 or q == 0 or qa == 0:
            raise ArithmeticError("zero_denominator")
        difference = abs(p1 * q - p * q1)
        # An exact acceptance decision. The diagnostic is not a rigorous error bound.
        adjacent_difference = abs(pa * q - p * qa)
        if (
            difference != 0
            and difference * 10 ** (dps + 10) <= abs(q1 * q)
            and adjacent_difference != 0
            and adjacent_difference * 10 ** (dps + 10) <= abs(qa * q)
        ):
            with mpmath.workdps(dps + 10):
                return mpf(p) / mpf(q), depth
        if depth == max_depth:
            return None
        depth = min(depth * 2, max_depth)


def constant_enclosure(
    a: Poly, b: Poly, depth: int, decimal_places: int | None = None
) -> tuple[Fraction, Fraction] | None:
    """Bound the limit for constant a > 0, b > 0 by adjacent convergents.

    The map t -> a/(b+t) reverses order on nonnegative reals. Its square
    contracts towards the positive root of t^2+b*t-a. Thus even and odd
    convergents enclose that root. Bounds exclude value rounding.
    Optional decimal endpoints are rounded outwards with exact integer arithmetic.
    """
    if len(a) != 1 or len(b) != 1 or a[0] <= 0 or b[0] <= 0:
        return None
    if depth < 2:
        raise ValueError("an enclosure requires depth >= 2")
    cs = convergents(a, b, (depth - 1, depth))
    left, right = (Fraction(*cs[n]) for n in (depth - 1, depth))
    lower, upper = min(left, right), max(left, right)
    if decimal_places is not None:
        if decimal_places < 0:
            raise ValueError("decimal places must be nonnegative")
        scale = 10**decimal_places
        lower = Fraction((lower.numerator * scale) // lower.denominator, scale)
        upper = Fraction(-((-upper.numerator * scale) // upper.denominator), scale)
    return lower, upper


def irrationality_delta(a: Poly, b: Poly, depth: int = 120) -> float | None:
    """Estimate delta in ``|x - p/q| = 1/q^(1+delta)`` from the reduced convergent at ``depth``."""
    cs = convergents(a, b, (depth, 2 * depth))
    p, q = cs[depth]
    g = gcd(p, q)
    p, q = p // g, q // g
    p2, q2 = cs[2 * depth]
    num = abs(p * q2 - p2 * q)
    if num == 0 or q <= 1:
        return None
    # |x - p/q| ~ num / (q * q2)
    log_err = math.log(num) - math.log(abs(q)) - math.log(abs(q2))
    return -1.0 - log_err / math.log(abs(q))


def _shift(p: Poly, k: int) -> Poly:
    """Coefficients of ``p(n + k)``."""
    out = [0] * len(p)
    for i, c in enumerate(p):
        for j in range(i + 1):
            out[j] += c * math.comb(i, j) * k ** (i - j)
    return tuple(out)


def _scale_divisor(g: int, ga: int) -> int:
    """Largest ``d`` with ``d | g`` and ``d^2 | ga`` (0 means no limit)."""
    if g == 0:
        return 1
    if ga == 0:
        ga = g * g
    d, p = 1, 2
    while p * p <= g and p < 100_000:
        while g % p == 0 and ga % (p * p) == 0:
            d *= p
            g //= p
            ga //= p * p
        while g % p == 0:
            g //= p
        p += 1 if p == 2 else 2
    if g > 1 and g < 10**12 and ga % (g * g) == 0:
        d *= g
    return d


def _div_linear(p: Poly, u: int) -> Poly | None:
    """Exact quotient of ``p(n)`` by ``(n + u)``, or ``None`` if not divisible."""
    deg = len(p) - 1
    if deg < 1:
        return None
    q = [0] * deg
    rem = 0
    carry = 0
    for i in range(deg, -1, -1):
        cur = p[i] + carry
        if i == 0:
            rem = cur
        else:
            q[i - 1] = cur
            carry = cur * (-u)
    return tuple(q) if rem == 0 else None


def reduce_contract(a: Poly, b: Poly) -> tuple[Poly, Poly]:
    """Apply (a, b) -> (a / (l(n) l(n-1)), b / l(n)) with l(n) = n + u while possible.

    Used only to find index hints. This function supplies no relation map or certificate.
    """
    changed = True
    while changed:
        changed = False
        for u in range(-3, 4):
            qb = _div_linear(b, u)
            if qb is None:
                continue
            # a(n) must be divisible by (n+u) and (n+u-1)
            qa1 = _div_linear(a, u)
            qa2 = _div_linear(qa1, u - 1) if qa1 is not None else None
            if qa2 is None or len(qa2) == 0:
                continue
            if qb[-1:] == (0,):
                continue
            a, b = qa2, qb
            changed = True
            break
    return a, b


def normalize(a: Poly, b: Poly) -> tuple[Poly, Poly]:
    """Heuristic index key. It does not certify equal values or map relation coefficients."""
    a, b = reduce_contract(a, b)
    best: tuple[int, Poly, Poly] | None = None
    for k in range(-4, 5):
        a2, b2 = _shift(a, k), _shift(b, k)
        if has_zero_term(a2, 8, start=2):  # a(1) only scales x: it may vanish
            continue
        # scaling: (a, b) ~ (d^2 a, d b): remove the largest d with d | b and d^2 | a
        g = 0
        for c in b2:
            g = gcd(g, c)
        ga = 0
        for c in a2:
            ga = gcd(ga, c)
        d = _scale_divisor(abs(g), abs(ga))
        if d > 1:
            a2 = tuple(c // (d * d) for c in a2)
            b2 = tuple(c // d for c in b2)
        lead = next((c for c in reversed(b2) if c != 0), 1)
        if lead < 0:
            b2 = tuple(-c for c in b2)
        size = sum(abs(c) for c in a2) + sum(abs(c) for c in b2)
        if best is None or (size, a2, b2) < (best[0], best[1], best[2]):
            best = (size, a2, b2)
    if best is None:
        return a, b
    return best[1], best[2]
