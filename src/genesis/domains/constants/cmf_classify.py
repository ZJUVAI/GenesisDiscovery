"""Exact coefficient matching for listed conservative matrix fields."""

from __future__ import annotations

from math import isqrt
from typing import Any

import sympy as sp

from genesis.domains.constants.cmf import Poly2

_X, _Y = sp.symbols("x y")
_SOURCE_URL = "https://arxiv.org/abs/2303.09318"
_SOURCE_LOCATION = "Example 19, item 3 (degree-3 family)"


def _expression(poly: Poly2) -> sp.Expr:
    return sp.expand(sum(coefficient * _X**i * _Y**j for (i, j), coefficient in poly.items()))


def _degree(poly: Poly2) -> int:
    return max((i + j for (i, j), coefficient in poly.items() if coefficient), default=-1)


def _coefficient(expression: sp.Expr, i: int, j: int) -> sp.Rational:
    return sp.Rational(sp.Poly(expression, _X, _Y).coeff_monomial(_X**i * _Y**j))


def _rational(value: sp.Expr) -> dict[str, str]:
    rational = sp.Rational(value)
    return {"numerator": str(rational.p), "denominator": str(rational.q)}


def _rational_square_root(value: sp.Rational) -> sp.Rational | None:
    if value < 0:
        return None
    numerator_root = isqrt(int(value.p))
    denominator_root = isqrt(int(value.q))
    if numerator_root * numerator_root != value.p or denominator_root * denominator_root != value.q:
        return None
    return sp.Rational(numerator_root, denominator_root)


def match_cubic_family(f: Poly2, fb: Poly2) -> dict[str, Any] | None:
    """Match a cubic pair to the centered zeta(3) cubic family over ``QQ``.

    The test tries the paper's dual field operation as well as the input order.
    It derives the unique translation from the degree-two coefficients, then
    checks every coefficient against

    ``f=(x+y)(x^2+xy+y^2+L)`` and
    ``fbar=(y-x)(x^2-xy+y^2+L)``.

    ``replay_exact`` means the polynomial coefficient identity was checked
    exactly. It does not prove that a continued-fraction limit equals a
    constant. ``rational_paper_parameter_C`` is present only when ``L=-C^2``
    has a rational real solution, so the paper's original parameter shift is
    rational too.
    """
    if _degree(f) != 3 or _degree(fb) != 3:
        return None
    orientations = (
        (False, f, fb),
        (
            True,
            {(j, i): coefficient for (i, j), coefficient in f.items()},
            {(j, i): -coefficient for (i, j), coefficient in fb.items()},
        ),
    )
    reference_f = _X**3 + 2 * _X**2 * _Y + 2 * _X * _Y**2 + _Y**3
    reference_fb = -(_X**3) + 2 * _X**2 * _Y - 2 * _X * _Y**2 + _Y**3

    for dual_applied, oriented_f, oriented_fb in orientations:
        x3 = oriented_f.get((3, 0), 0)
        if x3 == 0:
            continue
        scale = sp.Rational(1, x3)
        scaled_f = sp.expand(scale * _expression(oriented_f))
        scaled_fb = sp.expand(scale * _expression(oriented_fb))
        if any(
            _coefficient(scaled_f, i, 3 - i) != _coefficient(reference_f, i, 3 - i)
            or _coefficient(scaled_fb, i, 3 - i) != _coefficient(reference_fb, i, 3 - i)
            for i in range(4)
        ):
            continue

        # These shifts remove the quadratic terms produced by translating the
        # cubic leading form. They follow from A=3u+2v and B=4u+4v.
        A = _coefficient(scaled_f, 2, 0)
        B = _coefficient(scaled_f, 1, 1)
        shift_x = -A + B / 2
        shift_y = A - 3 * B / 4
        centered_f = sp.expand(
            scaled_f.subs({_X: _X + shift_x, _Y: _Y + shift_y}, simultaneous=True)
        )
        centered_fb = sp.expand(
            scaled_fb.subs({_X: _X + shift_x, _Y: _Y + shift_y}, simultaneous=True)
        )
        parameter = _coefficient(centered_f, 1, 0)
        expected_f = (_X + _Y) * (_X**2 + _X * _Y + _Y**2 + parameter)
        expected_fb = (_Y - _X) * (_X**2 - _X * _Y + _Y**2 + parameter)
        if sp.expand(centered_f - expected_f) != 0 or sp.expand(centered_fb - expected_fb) != 0:
            continue

        c_squared = _rational_square_root(-parameter)
        return {
            "scale": _rational(scale),
            "center_shift": {"x": _rational(shift_x), "y": _rational(shift_y)},
            "L": _rational(parameter),
            "dual_applied": dual_applied,
            "rational_paper_parameter_C": None if c_squared is None else _rational(c_squared),
            "rational_transform_to_paper_member": c_squared is not None,
            "source_url": _SOURCE_URL,
            "source_location": _SOURCE_LOCATION,
            "scope": "field_coefficients_only",
            "replay_exact": True,
        }
    return None
