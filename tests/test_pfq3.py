from fractions import Fraction

import mpmath
import sympy as sp

from genesis.domains.constants import pcf
from genesis.domains.constants.pfq3 import shift_matrix, trajectory_polys


def _audit_poly(coefficients: list[int] | list[str], variable: sp.Symbol) -> sp.Poly:
    expression = sum(
        sp.Rational(coefficient) * variable**power for power, coefficient in enumerate(coefficients)
    )
    return sp.Poly(expression, variable)


def _parameters() -> list[sp.Symbol]:
    return list(sp.symbols("a b c d e"))


def test_numerator_and_denominator_shift_formulas() -> None:
    a, b, c, d, e = _parameters()
    theta = sp.Matrix(
        [
            [0, a * b * c / (d + e - 2 - a - b - c)],
            [1, -((d - 1) * (e - 1) - a * b - a * c - b * c) / (d + e - 2 - a - b - c)],
        ]
    )
    numerator_expected = sp.eye(2) + theta / a
    assert all(
        sp.cancel(value) == 0 for value in shift_matrix([a, b, c, d, e], 0) - numerator_expected
    )

    shifted_d = d + 1
    theta_d = sp.Matrix(
        [
            [0, a * b * c / (shifted_d + e - 2 - a - b - c)],
            [
                1,
                -((shifted_d - 1) * (e - 1) - a * b - a * c - b * c)
                / (shifted_d + e - 2 - a - b - c),
            ],
        ]
    )
    denominator_expected = (sp.eye(2) + theta_d / d).inv()
    assert all(
        sp.cancel(value) == 0 for value in shift_matrix([a, b, c, d, e], 3) - denominator_expected
    )


def test_flatness_for_numerator_and_denominator_shift_pairs() -> None:
    parameters = _parameters()
    for first, second in ((0, 1), (0, 3), (3, 4)):
        first_then_second = parameters.copy()
        first_then_second[first] += 1
        second_then_first = parameters.copy()
        second_then_first[second] += 1
        left = shift_matrix(parameters, first) * shift_matrix(first_then_second, second)
        right = shift_matrix(parameters, second) * shift_matrix(second_then_first, first)
        assert all(sp.cancel(value) == 0 for value in left - right)


def test_negative_shift_is_inverse_of_previous_positive_shift() -> None:
    parameters = _parameters()
    for axis in (0, 3):
        previous = parameters.copy()
        previous[axis] -= 1
        product = shift_matrix(previous, axis) * shift_matrix(parameters, axis, -1)
        assert all(sp.cancel(value) == 0 for value in product - sp.eye(2))


def test_compound_trajectory_uses_fixed_right_product_order() -> None:
    start = [
        sp.Rational(1, 2),
        sp.Rational(1, 3),
        sp.Rational(1, 4),
        sp.Rational(5, 6),
        sp.Rational(7, 8),
    ]
    direction = [1, 1, 0, 0, 0]
    _, _, audit = trajectory_polys(
        [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(5, 6), Fraction(7, 8)],
        direction,
    )
    n = sp.Symbol("n")
    matrix = sp.Matrix(
        [
            [
                sum(
                    coefficient * n**power
                    for power, coefficient in enumerate(audit["T_coefficients"][row][col])
                )
                for col in range(2)
            ]
            for row in range(2)
        ]
    )
    position = [start[i] + (n - 1) * direction[i] for i in range(5)]
    expected = sp.eye(2)
    expected = expected * shift_matrix(position, 0)
    position[0] += 1
    expected = expected * shift_matrix(position, 1)
    denominator = sum(
        sp.Rational(coefficient) * n**power
        for power, coefficient in enumerate(audit["common_denominator_polynomial"])
    )
    expected *= denominator * audit["matrix_integer_scale"]
    assert all(sp.cancel(value) == 0 for value in matrix - expected)


def test_trajectory_recurrence_matches_exact_right_products() -> None:
    start = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(5, 6), Fraction(7, 8)]
    a, b, audit = trajectory_polys(start, [1, 0, 0, 0, 0])
    n = sp.Symbol("n")
    transfer = sp.Matrix(
        [
            [
                sum(
                    coefficient * n**power
                    for power, coefficient in enumerate(audit["T_coefficients"][row][col])
                )
                for col in range(2)
            ]
            for row in range(2)
        ]
    )
    raw_a = sp.Poly.from_list(list(reversed(audit["raw_a"])), gens=n)
    raw_b = sp.Poly.from_list(list(reversed(audit["raw_b"])), gens=n)

    product = sp.eye(2)
    vectors = [[sp.Integer(0), sp.Integer(1)]]
    matrices = [sp.eye(2)]
    for index in range(1, 6):
        current = transfer.subs(n, index)
        matrices.append(current)
        product = product * current
        vectors.append([product[0, 1], product[1, 1]])

    scales = [sp.Integer(1)]
    for index in range(1, 6):
        scales.append(scales[-1] * transfer[0, 1].subs(n, index - 1))
    scaled = [[scales[index] * value for value in vector] for index, vector in enumerate(vectors)]
    for index in range(3, 6):
        for component in range(2):
            assert (
                sp.cancel(
                    scaled[index][component]
                    - raw_b.eval(index) * scaled[index - 1][component]
                    - raw_a.eval(index) * scaled[index - 2][component]
                )
                == 0
            )
    assert a == audit["final_a"]
    assert b == audit["final_b"]
    assert any(a) and any(b)


def test_audit_records_exact_termwise_factor_reduction() -> None:
    start = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(5, 6), Fraction(7, 8)]
    _, _, audit = trajectory_polys(start, [1, 0, 0, 0, 0])
    assert audit["reductions"]
    n = sp.Symbol("n")
    for reduction in audit["reductions"]:
        g = _audit_poly(reduction["factor"], n)
        a_before = _audit_poly(reduction["a_before"], n)
        b_before = _audit_poly(reduction["b_before"], n)
        a_after = _audit_poly(reduction["a_after"], n)
        b_after = _audit_poly(reduction["b_after"], n)
        factor_previous = g.as_expr().subs(n, n - 1)
        assert sp.Poly(
            a_before.as_expr() - a_after.as_expr() * g.as_expr() * factor_previous, n
        ).is_zero
        assert sp.Poly(b_before.as_expr() - b_after.as_expr() * g.as_expr(), n).is_zero


def test_trajectory_rejects_zero_direction() -> None:
    start = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(5, 6), Fraction(7, 8)]
    try:
        trajectory_polys(start, [0, 0, 0, 0, 0])
    except ValueError as error:
        assert "direction" in str(error)
    else:
        raise AssertionError("zero direction must be rejected")


def test_integer_content_reduction_replays_exactly() -> None:
    start = [Fraction(1), Fraction(1), Fraction(1, 2), Fraction(5, 2), Fraction(5, 2)]
    a, b, audit = trajectory_polys(start, [1, 1, 1, 2, 2])
    divisor = audit["content_divisor"]
    assert divisor == 2**18
    assert audit["integer_a_before_content"] == [value * divisor**2 for value in a]
    assert audit["integer_b_before_content"] == [value * divisor for value in b]
    assert audit["content_value_factor"] == {"numerator": "1", "denominator": str(divisor)}


def test_content_reduced_catalan_control_relation_at_80_digits() -> None:
    start = [Fraction(1), Fraction(1), Fraction(1, 2), Fraction(5, 2), Fraction(5, 2)]
    a, b, _ = trajectory_polys(start, [1, 1, 1, 2, 2])
    convergent = pcf.convergents(tuple(a), tuple(b), (400,))[400]
    with mpmath.workdps(80):
        value = mpmath.mpf(convergent[0]) / convergent[1]
        residual = 2 * value * mpmath.catalan - 14 * mpmath.catalan + 13
        assert abs(residual) < mpmath.mpf("1e-70")


def test_constant_recurrence_content_reduction() -> None:
    from genesis.domains.constants.pfq3 import _content_reduce

    assert _content_reduce([72], [-12]) == ([2], [-2], 6)
    assert _content_reduce([0], [12]) == ([0], [12], 1)
