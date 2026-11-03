"""Bounded, reproducible sampling of CMF conjugate-pair coefficient vectors.

The sampler covers only the integer combinations in ``[-coeff_range, coeff_range]``
of the exact nullspace basis returned by :mod:`cmf`. It does not claim coverage of
all conservative matrix fields or equivalence under arbitrary changes of variables.
"""

from __future__ import annotations

import itertools
import random
from math import gcd
from typing import TypedDict

from genesis.domains.constants import cmf


class SampleRecord(TypedDict):
    f: list[list[int]]
    fb: list[list[int]]
    sample_index: int


PairKey = tuple[tuple[tuple[int, int, int], ...], tuple[tuple[int, int, int], ...]]


def _primitive_vector(vector: tuple[int, ...]) -> tuple[int, ...]:
    divisor = 0
    for value in vector:
        divisor = gcd(divisor, abs(value))
    if not divisor:
        return vector
    primitive = tuple(value // divisor for value in vector)
    first = next((value for value in primitive if value), 0)
    return tuple(-value for value in primitive) if first < 0 else primitive


def _poly_key(poly: cmf.Poly2) -> tuple[tuple[int, int, int], ...]:
    return tuple((i, j, c) for (i, j), c in sorted(poly.items()) if c)


def canonical_pair_key(f: cmf.Poly2, fb: cmf.Poly2, shift_bound: int = 2) -> tuple[PairKey, ...]:
    """Return a primitive key, deduplicated only over simultaneous bounded shifts.

    Both polynomials are translated by the same integer ``(dx, dy)`` in the
    square ``[-shift_bound, shift_bound]^2``. This is a finite deduplication rule,
    not a general CMF equivalence test.
    """
    if shift_bound < 0:
        raise ValueError("shift_bound must be nonnegative")
    keys: set[PairKey] = set()
    for dx, dy in itertools.product(range(-shift_bound, shift_bound + 1), repeat=2):
        moved_f = cmf._shift(f, dx, dy)
        moved_fb = cmf._shift(fb, dx, dy)
        mons = sorted(set(moved_f) | set(moved_fb))
        vector = _primitive_vector(
            tuple(moved_f.get(mon, 0) for mon in mons) + tuple(moved_fb.get(mon, 0) for mon in mons)
        )
        size = len(mons)
        moved_f = {mon: value for mon, value in zip(mons, vector[:size], strict=True) if value}
        moved_fb = {mon: value for mon, value in zip(mons, vector[size:], strict=True) if value}
        keys.add((_poly_key(moved_f), _poly_key(moved_fb)))
    return tuple(sorted(keys))


def _encode(poly: cmf.Poly2) -> list[list[int]]:
    return [[i, j, value] for (i, j), value in sorted(poly.items()) if value]


def _has_bounded_homogeneous_shift(f: cmf.Poly2, fb: cmf.Poly2, shift_bound: int) -> bool:
    """Check whether a simultaneous bounded integer shift makes both homogeneous."""
    for dx, dy in itertools.product(range(-shift_bound, shift_bound + 1), repeat=2):
        moved_f = cmf._shift(f, dx, dy)
        moved_fb = cmf._shift(fb, dx, dy)
        degrees_f = {i + j for i, j in moved_f}
        degrees_fb = {i + j for i, j in moved_fb}
        if len(degrees_f) == len(degrees_fb) == 1:
            return True
    return False


def sample_pairs(
    degree: int,
    coeff_range: int,
    sample_size: int,
    seed: int,
) -> tuple[list[SampleRecord], dict[str, int]]:
    """Sample distinct nullspace coefficient vectors and keep valid nontrivial pairs.

    ``sample_index`` is the flat index in lexicographic product order over
    ``[-coeff_range, coeff_range]``. Counts describe every sampled vector's first
    disposition, so accepted plus rejected counts equal ``sampled``.
    """
    if degree < 1 or degree > 4:
        raise ValueError("degree must be between 1 and 4")
    if coeff_range < 1:
        raise ValueError("coeff_range must be at least 1")
    if sample_size < 0:
        raise ValueError("sample_size must be nonnegative")

    mons, basis = cmf.nullspace_basis(degree)
    dimension = len(basis)
    side = 2 * coeff_range + 1
    total = side**dimension
    if total.bit_length() > 63:
        raise ValueError("coefficient grid is too large for bounded sampling")
    count = min(sample_size, total)
    indices = sorted(random.Random(seed).sample(range(total), count))
    counts = {
        "grid_size": total,
        "sampled": len(indices),
        "zero": 0,
        "trivial": 0,
        "homogeneous": 0,
        "translated_homogeneous": 0,
        "not_conjugate": 0,
        "duplicate_shift_class": 0,
        "accepted": 0,
    }
    records: list[SampleRecord] = []
    seen: set[PairKey] = set()
    n = len(mons)
    for index in indices:
        code = index
        combo = [0] * dimension
        for position in range(dimension - 1, -1, -1):
            code, digit = divmod(code, side)
            combo[position] = digit - coeff_range
        if not any(combo):
            counts["zero"] += 1
            continue
        vector = [
            sum(coefficient * basis[column][entry] for column, coefficient in enumerate(combo))
            for entry in range(2 * n)
        ]
        vector = list(_primitive_vector(tuple(vector)))
        f = {mons[i]: vector[i] for i in range(n) if vector[i]}
        fb = {mons[i]: vector[n + i] for i in range(n) if vector[n + i]}
        if not f or not fb or not any(i + j > 0 for i, j in f) or not any(i + j > 0 for i, j in fb):
            counts["trivial"] += 1
            continue
        degrees_f = {i + j for i, j in f}
        degrees_fb = {i + j for i, j in fb}
        if len(degrees_f) == len(degrees_fb) == 1:
            counts["homogeneous"] += 1
            continue
        if _has_bounded_homogeneous_shift(f, fb, 2):
            counts["translated_homogeneous"] += 1
            continue
        if not cmf.is_conjugate(f, fb):
            counts["not_conjugate"] += 1
            continue
        key = canonical_pair_key(f, fb)
        if any(variant in seen for variant in key):
            counts["duplicate_shift_class"] += 1
            continue
        seen.update(key)
        records.append({"f": _encode(f), "fb": _encode(fb), "sample_index": index})
        counts["accepted"] += 1
    return records, counts


def diagonal_polys(
    f: cmf.Poly2, fb: cmf.Poly2, s: int = 0, t: int = 0
) -> tuple[list[int], list[int]]:
    """Return exact raw ``(a(n), b(n))`` for a diagonal CMF path.

    These are the polynomial recurrence coefficients from the second-column
    recurrence, with ``T(n) = MX(n+s,n+t) MY(n+s+1,n+t)``. They describe the
    tail recurrence for ``n >= 3``; the independent initial values and the
    map from its limit to the CMF path value are not certified here. Shift the
    index explicitly if the leading numerator term vanishes at the first row.
    """
    import sympy as sp

    n = sp.Symbol("n")
    b_coeffs, a2, _ = cmf.matrices(f, fb)
    x = n + s
    y = n + t
    bx = sum(coefficient * x**i for i, coefficient in enumerate(b_coeffs))
    bx1 = sum(coefficient * (x + 1) ** i for i, coefficient in enumerate(b_coeffs))
    mx = sp.Matrix([[0, bx], [1, cmf.peval2(a2, x, y)]])
    my = sp.Matrix(
        [
            [
                sum(value * (x + 1) ** i * y**j for (i, j), value in fb.items()),
                bx1,
            ],
            [1, sum(value * (x + 1) ** i * y**j for (i, j), value in f.items())],
        ]
    )
    transfer = mx * my
    A, B, _, D = (sp.expand(value) for value in transfer)
    if sp.Poly(B, n).is_zero:
        raise ValueError("diagonal transfer has identically zero upper-right entry")
    b_poly = sp.expand(D * B.subs(n, n - 1) + A.subs(n, n - 1) * B)
    determinant_prev = sp.expand(transfer.det().subs(n, n - 1))
    a_poly = sp.expand(-determinant_prev * B * B.subs(n, n - 2))

    def coefficients(expression: sp.Expr) -> list[int]:
        polynomial = sp.Poly(expression, n)
        if polynomial.is_zero:
            return [0]
        rationals = [sp.Rational(polynomial.nth(i)) for i in range(polynomial.degree() + 1)]
        if any(value.q != 1 for value in rationals):
            raise ArithmeticError("diagonal recurrence has noninteger coefficients")
        values = [int(value) for value in rationals]
        while len(values) > 1 and values[-1] == 0:
            values.pop()
        return values

    return coefficients(a_poly), coefficients(b_poly)
