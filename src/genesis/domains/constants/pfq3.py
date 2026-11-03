"""Exact rank-two contiguous matrices for the generalized hypergeometric 3F2."""

from __future__ import annotations

from fractions import Fraction
from math import gcd, lcm
from typing import Any

import sympy as sp

_N = sp.Symbol("n")


def _parameter(value: sp.Expr) -> sp.Expr:
    if isinstance(value, (str, float)):
        raise ValueError("parameters must be SymPy expressions or exact numbers")
    expression = sp.sympify(value)
    if expression.has(sp.Float):
        raise ValueError("3F2 parameters must be exact")
    return expression


def _theta(parameters: list[sp.Expr]) -> sp.Matrix:
    a, b, c, d, e = parameters
    k2 = sp.expand(d + e - 2 - a - b - c)
    k1 = sp.expand((d - 1) * (e - 1) - a * b - a * c - b * c)
    if k2 == 0:
        raise ValueError("3F2 companion matrix is singular when k2 is zero")
    return sp.Matrix([[0, sp.cancel(a * b * c / k2)], [1, sp.cancel(-k1 / k2)]])


def _positive_shift(parameters: list[sp.Expr], axis: int) -> sp.Matrix:
    if type(axis) is not int or not 0 <= axis < 5:
        raise ValueError("axis must be an integer from 0 through 4")
    theta = _theta(parameters)
    identity = sp.eye(2)
    if axis < 3:
        parameter = parameters[axis]
        if parameter == 0:
            raise ValueError("numerator parameter shift is singular at zero")
        matrix = identity + theta / parameter
        return matrix.applyfunc(sp.cancel)

    shifted = list(parameters)
    shifted[axis] += 1
    parameter = parameters[axis]
    if parameter == 0:
        raise ValueError("denominator parameter shift is singular at zero")
    matrix = identity + _theta(shifted) / parameter
    if sp.cancel(matrix.det()) == 0:
        raise ValueError("denominator parameter shift matrix is singular")
    return matrix.inv().applyfunc(sp.cancel)


def shift_matrix(parameters: list[sp.Expr], axis: int, sign: int = 1) -> sp.Matrix:
    """Return the exact 2x2 3F2 contiguous matrix for one signed unit shift.

    Parameters are ordered ``[a, b, c, d, e]``. The three numerator
    parameters use ``I + Theta/p_i`` for a positive shift. The two denominator
    parameters use the inverse of ``I + Theta(p+e_i)/p_i``. A negative shift
    is the inverse positive shift evaluated at ``p-e_i``.
    """
    if len(parameters) != 5:
        raise ValueError("3F2 requires five parameters [a,b,c,d,e]")
    if sign not in (-1, 1):
        raise ValueError("sign must be +1 or -1")
    values = [_parameter(value) for value in parameters]
    if type(axis) is not int or not 0 <= axis < 5:
        raise ValueError("axis must be an integer from 0 through 4")
    if sign == 1:
        return _positive_shift(values, axis)
    values[axis] -= 1
    matrix = _positive_shift(values, axis)
    if sp.cancel(matrix.det()) == 0:
        raise ValueError("negative parameter shift matrix is singular")
    return matrix.inv().applyfunc(sp.cancel)


def _exact_fraction(value: Fraction | int) -> sp.Rational:
    if isinstance(value, bool) or not isinstance(value, (Fraction, int)):
        raise ValueError("trajectory start values must be Fraction or int")
    if isinstance(value, Fraction):
        return sp.Rational(value.numerator, value.denominator)
    return sp.Rational(value)


def _poly_coefficients(poly: sp.Poly, integer: bool = False) -> list[int] | list[str]:
    if poly.is_zero:
        return [0] if integer else ["0"]
    coefficients: list[Any] = []
    for index in range(poly.degree() + 1):
        value = sp.Rational(poly.nth(index))
        if integer:
            if value.q != 1:
                raise ArithmeticError("expected integer polynomial coefficient")
            coefficients.append(int(value))
        else:
            coefficients.append(str(value))
    while len(coefficients) > 1 and coefficients[-1] in (0, "0"):
        coefficients.pop()
    return coefficients


def _integer_poly(expression: sp.Expr) -> sp.Poly:
    polynomial = sp.Poly(sp.expand(expression), _N, domain=sp.QQ)
    if polynomial.is_zero:
        return polynomial
    if any(sp.Rational(polynomial.nth(index)).q != 1 for index in range(polynomial.degree() + 1)):
        raise ArithmeticError("expected an integer recurrence polynomial")
    return polynomial


def _positive_integer_roots(poly: sp.Poly) -> list[int]:
    return sorted(int(root) for root in poly.ground_roots() if root.q == 1 and root > 0)


def _matrix_polynomial(
    parameters: list[sp.Expr], direction: list[int]
) -> tuple[sp.Matrix, sp.Poly, int]:
    position = [parameters[i] + (_N - 1) * direction[i] for i in range(5)]
    transfer = sp.eye(2)
    for axis, amount in enumerate(direction):
        sign = 1 if amount > 0 else -1
        for _ in range(abs(amount)):
            matrix = shift_matrix(position, axis, sign)
            transfer = transfer * matrix
            position[axis] += sign

    denominators = [sp.denom(sp.cancel(entry)) for entry in transfer]
    common = sp.Poly(1, _N, domain=sp.QQ)
    for denominator in denominators:
        common = sp.lcm(common, sp.Poly(denominator, _N, domain=sp.QQ))
    cleared = transfer.applyfunc(lambda entry: sp.cancel(common.as_expr() * entry))
    polynomial_matrix = cleared.applyfunc(lambda entry: sp.expand(entry))
    entries = [sp.Poly(entry, _N, domain=sp.QQ) for entry in polynomial_matrix]
    coefficient_denominators = [
        int(sp.Rational(coefficient).q) for poly in entries for _, coefficient in poly.terms()
    ]
    coefficient_scale = lcm(*coefficient_denominators) if coefficient_denominators else 1
    integer_matrix = polynomial_matrix.applyfunc(lambda entry: sp.expand(coefficient_scale * entry))
    if any(not sp.Poly(entry, _N, domain=sp.QQ).is_zero for entry in integer_matrix):
        for entry in integer_matrix:
            _integer_poly(entry)
    return integer_matrix, common, coefficient_scale


def _termwise_reduce(a: sp.Poly, b: sp.Poly) -> tuple[sp.Poly, sp.Poly, list[dict[str, Any]]]:
    reductions: list[dict[str, Any]] = []
    while True:
        a_shifted = sp.Poly(a.as_expr().subs(_N, _N + 1), _N, domain=sp.QQ)
        common = b.gcd(a).gcd(a_shifted)
        if common.is_zero or common.degree() <= 0:
            break
        factor = common.as_expr()
        denominator = sp.expand(factor * factor.subs(_N, _N - 1))
        quotient_a, remainder_a = sp.div(a, sp.Poly(denominator, _N, domain=sp.QQ))
        quotient_b, remainder_b = sp.div(b, common)
        if not remainder_a.is_zero or not remainder_b.is_zero:
            break
        if quotient_a.degree() >= a.degree() and quotient_b.degree() >= b.degree():
            break
        reductions.append(
            {
                "factor": _poly_coefficients(common),
                "a_before": _poly_coefficients(a),
                "b_before": _poly_coefficients(b),
                "a_after": _poly_coefficients(quotient_a),
                "b_after": _poly_coefficients(quotient_b),
            }
        )
        a, b = quotient_a, quotient_b
    return a, b, reductions


def _clear_recurrence_scale(a: sp.Poly, b: sp.Poly) -> tuple[list[int], list[int], int]:
    denominators = [
        int(sp.Rational(poly.nth(index)).q) for poly in (a, b) for index in range(poly.degree() + 1)
    ]
    scale = lcm(*denominators) if denominators else 1
    scaled_a = sp.Poly(sp.expand(a.as_expr() * scale**2), _N, domain=sp.QQ)
    scaled_b = sp.Poly(sp.expand(b.as_expr() * scale), _N, domain=sp.QQ)
    return (
        [int(value) for value in _poly_coefficients(scaled_a, integer=True)],
        [int(value) for value in _poly_coefficients(scaled_b, integer=True)],
        scale,
    )


def _content_reduce(a: list[int], b: list[int]) -> tuple[list[int], list[int], int]:
    """Remove the exact common PCF scale ``(d**2, d)`` from integer coefficients."""
    content_a = gcd(*a)
    content_b = gcd(*b)
    if content_a == 0 or content_b == 0:
        return a, b, 1
    divisor = 1
    for prime, exponent_b in sp.factorint(content_b).items():
        prime_int = int(prime)
        for _ in range(int(exponent_b)):
            if content_a % (prime_int * prime_int):
                break
            divisor *= prime_int
            content_a //= prime_int * prime_int
    return (
        [value // (divisor * divisor) for value in a],
        [value // divisor for value in b],
        divisor,
    )


def trajectory_polys(
    start: list[Fraction], direction: list[int]
) -> tuple[list[int], list[int], dict[str, Any]]:
    """Return an exact independent PCF for a rank-two 3F2 parameter trajectory.

    ``T(n)`` is the fixed-order product of signed unit shifts from
    ``start + (n-1)*direction`` to ``start + n*direction``. The continued
    fraction is derived from the second-column recurrence of the right product
    ``P_n=T(1) ... T(n)``. The audit stores the exact polynomial matrix and each
    exact termwise reduction. It does not certify a value map to a 3F2 function.
    """
    if len(start) != 5 or len(direction) != 5:
        raise ValueError("start and direction must each have five entries")
    if any(type(value) is not int for value in direction):
        raise ValueError("direction entries must be integers")
    parameters = [_exact_fraction(value) for value in start]
    if not any(direction):
        raise ValueError("trajectory direction must be nonzero")
    integer_matrix, common_denominator, matrix_scale = _matrix_polynomial(parameters, direction)
    if _positive_integer_roots(common_denominator):
        raise ValueError("trajectory shift has a pole at a positive integer step")
    matrix_det = sp.Poly(sp.expand(integer_matrix.det()), _N, domain=sp.QQ)
    if matrix_det.is_zero:
        raise ValueError("trajectory transfer matrix is identically singular")
    B = sp.Poly(integer_matrix[0, 1], _N, domain=sp.QQ)
    if B.is_zero:
        raise ValueError("trajectory transfer matrix has identically zero B(n)")
    if _positive_integer_roots(B):
        raise ValueError("trajectory transfer matrix has B(n)=0 at a positive integer step")
    singular_steps = _positive_integer_roots(matrix_det)
    if singular_steps:
        raise ValueError("trajectory transfer matrix is singular at a positive integer step")

    A = sp.Poly(integer_matrix[0, 0], _N, domain=sp.QQ)
    D = sp.Poly(integer_matrix[1, 1], _N, domain=sp.QQ)
    B_prev = sp.Poly(B.as_expr().subs(_N, _N - 1), _N, domain=sp.QQ)
    A_prev = sp.Poly(A.as_expr().subs(_N, _N - 1), _N, domain=sp.QQ)
    det_prev = sp.Poly(matrix_det.as_expr().subs(_N, _N - 1), _N, domain=sp.QQ)
    B_prev2 = sp.Poly(B.as_expr().subs(_N, _N - 2), _N, domain=sp.QQ)
    raw_b = sp.Poly(
        sp.expand(D.as_expr() * B_prev.as_expr() + A_prev.as_expr() * B.as_expr()), _N, domain=sp.QQ
    )
    raw_a = sp.Poly(
        sp.expand(-det_prev.as_expr() * B.as_expr() * B_prev2.as_expr()), _N, domain=sp.QQ
    )
    if raw_a.is_zero or raw_b.is_zero:
        raise ValueError("trajectory produces a degenerate recurrence")
    _integer_poly(raw_a.as_expr())
    _integer_poly(raw_b.as_expr())

    reduced_a, reduced_b, reductions = _termwise_reduce(raw_a, raw_b)
    integer_a, integer_b, scale = _clear_recurrence_scale(reduced_a, reduced_b)
    final_a, final_b, content_divisor = _content_reduce(integer_a, integer_b)
    matrix_coefficients = [
        [
            [
                int(value)
                for value in _poly_coefficients(
                    sp.Poly(integer_matrix[row, col], _N, domain=sp.QQ), integer=True
                )
            ]
            for col in range(2)
        ]
        for row in range(2)
    ]
    audit: dict[str, Any] = {
        "source": "rank2_3F2_contiguous_matrices",
        "matrix_source": "RamanujanTools pfq.py and cmf/d_finite.py formulas",
        "scope": "independent_pcf_coefficients_only",
        "value_map_certified": False,
        "start": [_rational_text(value) for value in parameters],
        "direction": list(direction),
        "axis_order": [axis for axis, amount in enumerate(direction) for _ in range(abs(amount))],
        "common_denominator_polynomial": _poly_coefficients(common_denominator),
        "matrix_integer_scale": matrix_scale,
        "T_coefficients": matrix_coefficients,
        "det_T": [int(value) for value in _poly_coefficients(matrix_det, integer=True)],
        "raw_a": [int(value) for value in _poly_coefficients(raw_a, integer=True)],
        "raw_b": [int(value) for value in _poly_coefficients(raw_b, integer=True)],
        "reductions": reductions,
        "final_scale": scale,
        "integer_a_before_content": integer_a,
        "integer_b_before_content": integer_b,
        "content_divisor": content_divisor,
        "content_value_factor": {"numerator": "1", "denominator": str(content_divisor)},
        "final_a": final_a,
        "final_b": final_b,
    }
    return final_a, final_b, audit


def _rational_text(value: sp.Expr) -> dict[str, str]:
    rational = sp.Rational(value)
    return {"numerator": str(rational.p), "denominator": str(rational.q)}
