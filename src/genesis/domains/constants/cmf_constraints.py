"""Exact, finite constraint search for conservative matrix fields.

Coordinates refer to the integer nullspace basis from :mod:`cmf`. The search
uses quadratic equations for mixed terms of ``f * fbar`` and exact bounds to
prune partial assignments. It exhausts only the selected coefficient box.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterator
from typing import TypedDict

from genesis.domains.constants import cmf


class QuadraticTerm(TypedDict):
    left: int
    right: int
    coefficient: int


class QuadraticEquation(TypedDict):
    monomial: list[int]
    terms: list[QuadraticTerm]


class ConstraintSystem(TypedDict):
    degree: int
    monomials: list[list[int]]
    basis: list[list[int]]
    variable_order: list[int]
    equations: list[QuadraticEquation]


class ConstraintRecord(TypedDict):
    f: list[list[int]]
    fb: list[list[int]]
    combo: list[int]
    coefficients: list[int]
    homogeneous: bool
    translated_homogeneous: bool
    sample_index: int


def _pair_monomial_coefficients(
    f_left: cmf.Poly2, fb_right: cmf.Poly2, f_right: cmf.Poly2, fb_left: cmf.Poly2
) -> dict[tuple[int, int], int]:
    result = cmf._mul(f_left, fb_right)
    if f_left is not f_right or fb_left is not fb_right:
        for monomial, coefficient in cmf._mul(f_right, fb_left).items():
            result[monomial] = result.get(monomial, 0) + coefficient
    return {monomial: value for monomial, value in result.items() if value}


def constraint_system(degree: int) -> ConstraintSystem:
    """Build the exact quadratic system in natural nullspace coordinates.

    The nullspace basis is the coordinate definition. ``variable_order`` gives
    the deterministic search order: coordinates with the greatest degree and
    mixed-term support are assigned first. Prefixes to :func:`search_block`
    use this order.
    """
    if degree < 1 or degree > 4:
        raise ValueError("degree must be between 1 and 4")
    monomials, basis = cmf.nullspace_basis(degree)
    n = len(monomials)
    fields: list[tuple[cmf.Poly2, cmf.Poly2]] = []
    for coordinate in basis:
        fields.append(
            (
                {monomials[i]: coordinate[i] for i in range(n) if coordinate[i]},
                {monomials[i]: coordinate[n + i] for i in range(n) if coordinate[n + i]},
            )
        )

    quadratic: dict[tuple[int, int], dict[tuple[int, int], int]] = {}
    monomials_in_product: set[tuple[int, int]] = set()
    for left in range(len(basis)):
        for right in range(left, len(basis)):
            coefficients = _pair_monomial_coefficients(
                fields[left][0], fields[right][1], fields[right][0], fields[left][1]
            )
            for monomial, coefficient in coefficients.items():
                if monomial[0] > 0 and monomial[1] > 0 and coefficient:
                    monomials_in_product.add(monomial)
                    quadratic.setdefault(monomial, {})[(left, right)] = coefficient

    equations: list[QuadraticEquation] = []
    for monomial in sorted(monomials_in_product, key=lambda item: (sum(item), item)):
        equation_terms: list[QuadraticTerm] = [
            {"left": left, "right": right, "coefficient": coefficient}
            for (left, right), coefficient in sorted(quadratic[monomial].items())
        ]
        equations.append({"monomial": list(monomial), "terms": equation_terms})

    def coordinate_score(index: int) -> tuple[int, int, int]:
        support = [
            sum(monomial)
            for polynomial in fields[index]
            for monomial, coefficient in polynomial.items()
            if coefficient and monomial[0] > 0 and monomial[1] > 0
        ]
        equation_support = sum(
            1
            for equation in equations
            for term in equation["terms"]
            if index in (term["left"], term["right"])
        )
        return (max(support, default=-1), equation_support, index)

    variable_order = sorted(range(len(basis)), key=coordinate_score, reverse=True)
    return {
        "degree": degree,
        "monomials": [list(monomial) for monomial in monomials],
        "basis": basis,
        "variable_order": variable_order,
        "equations": equations,
    }


def _decode(system: ConstraintSystem, coefficients: list[int]) -> tuple[cmf.Poly2, cmf.Poly2]:
    monomials = [(monomial[0], monomial[1]) for monomial in system["monomials"]]
    n = len(monomials)
    basis = system["basis"]
    vector = [
        sum(coefficients[index] * basis[index][entry] for index in range(len(basis)))
        for entry in range(2 * n)
    ]
    f = {monomials[i]: vector[i] for i in range(n) if vector[i]}
    fb = {monomials[i]: vector[n + i] for i in range(n) if vector[n + i]}
    return f, fb


def _encode(poly: cmf.Poly2) -> list[list[int]]:
    return [[i, j, coefficient] for (i, j), coefficient in sorted(poly.items()) if coefficient]


def _homogeneous(poly: cmf.Poly2) -> bool:
    return len({i + j for i, j in poly}) == 1


def _translated_homogeneous(f: cmf.Poly2, fb: cmf.Poly2, bound: int = 2) -> bool:
    for dx, dy in itertools.product(range(-bound, bound + 1), repeat=2):
        if _homogeneous(cmf._shift(f, dx, dy)) and _homogeneous(cmf._shift(fb, dx, dy)):
            return True
    return False


def _residual_possible(
    equation: QuadraticEquation,
    values: list[int | None],
    coeff_range: int,
) -> bool:
    partial = 0
    remaining_bound = 0
    for term in equation["terms"]:
        left, right, coefficient = term["left"], term["right"], term["coefficient"]
        left_value, right_value = values[left], values[right]
        if left_value is not None and right_value is not None:
            partial += coefficient * left_value * right_value
        elif left == right or (left_value is None and right_value is None):
            remaining_bound += abs(coefficient) * coeff_range * coeff_range
        else:
            known = left_value if left_value is not None else right_value
            assert known is not None
            remaining_bound += abs(coefficient * known) * coeff_range
    return abs(partial) <= remaining_bound


def _combo_index(coefficients: list[int], coeff_range: int) -> int:
    side = 2 * coeff_range + 1
    index = 0
    for value in coefficients:
        index = index * side + value + coeff_range
    return index


def search_block(
    degree: int,
    coeff_range: int,
    prefix: tuple[int, ...] = (),
) -> tuple[list[ConstraintRecord], dict[str, int | bool]]:
    """Exhaust one prefix block of the coefficient grid.

    Prefix values follow ``constraint_system(degree)["variable_order"]``. Blocks
    with the same prefix length partition the whole grid. ``covered_assignments``
    includes both pruned subtrees and exact leaves, so equality with
    ``block_assignments`` certifies complete coverage of this finite block.
    """
    if coeff_range < 0:
        raise ValueError("coeff_range must be nonnegative")
    system = constraint_system(degree)
    order = system["variable_order"]
    dimension = len(order)
    side = 2 * coeff_range + 1
    if len(prefix) > dimension or any(abs(value) > coeff_range for value in prefix):
        raise ValueError("prefix is outside the coefficient grid")
    block_assignments = side ** (dimension - len(prefix))
    equations = system["equations"]
    values: list[int | None] = [None] * dimension
    for index, value in zip(order[: len(prefix)], prefix, strict=True):
        values[index] = value

    counts: dict[str, int | bool] = {
        "grid_assignments": side**dimension,
        "block_assignments": block_assignments,
        "covered_assignments": 0,
        "pruned_assignments": 0,
        "pruned_nodes": 0,
        "exact_leaves": 0,
        "quadratic_solutions": 0,
        "zero_or_trivial": 0,
        "no_mixed_terms": 0,
        "exact_replay_failures": 0,
        "accepted": 0,
        "complete": False,
    }
    records: list[ConstraintRecord] = []
    branch_values = (
        0,
        *itertools.chain.from_iterable((value, -value) for value in range(1, coeff_range + 1)),
    )

    def visit(depth: int) -> None:
        remaining = dimension - depth
        for equation in equations:
            if not _residual_possible(equation, values, coeff_range):
                subtree = side**remaining
                counts["pruned_nodes"] = int(counts["pruned_nodes"]) + 1
                counts["pruned_assignments"] = int(counts["pruned_assignments"]) + subtree
                counts["covered_assignments"] = int(counts["covered_assignments"]) + subtree
                return
        if depth == dimension:
            counts["exact_leaves"] = int(counts["exact_leaves"]) + 1
            counts["covered_assignments"] = int(counts["covered_assignments"]) + 1
            if any(value is None for value in values):
                raise AssertionError("incomplete leaf assignment")
            coefficients = [value for value in values if value is not None]
            if any(
                sum(
                    term["coefficient"] * coefficients[term["left"]] * coefficients[term["right"]]
                    for term in equation["terms"]
                )
                != 0
                for equation in equations
            ):
                raise AssertionError("quadratic pruning accepted a nonzero residual")
            counts["quadratic_solutions"] = int(counts["quadratic_solutions"]) + 1
            f, fb = _decode(system, coefficients)
            if not f or not fb:
                counts["zero_or_trivial"] = int(counts["zero_or_trivial"]) + 1
                return
            mixed = any(i > 0 and j > 0 for i, j in (*f.keys(), *fb.keys()))
            if not mixed:
                counts["no_mixed_terms"] = int(counts["no_mixed_terms"]) + 1
                return
            if not cmf.is_conjugate(f, fb):
                counts["exact_replay_failures"] = int(counts["exact_replay_failures"]) + 1
                return
            records.append(
                {
                    "f": _encode(f),
                    "fb": _encode(fb),
                    "combo": coefficients,
                    "coefficients": coefficients,
                    "homogeneous": _homogeneous(f) and _homogeneous(fb),
                    "translated_homogeneous": _translated_homogeneous(f, fb),
                    "sample_index": _combo_index(coefficients, coeff_range),
                }
            )
            counts["accepted"] = int(counts["accepted"]) + 1
            return
        coordinate = order[depth]
        if values[coordinate] is not None:
            visit(depth + 1)
            return
        for value in branch_values:
            values[coordinate] = value
            visit(depth + 1)
        values[coordinate] = None

    visit(len(prefix))
    counts["complete"] = counts["covered_assignments"] == block_assignments
    if not counts["complete"]:
        raise AssertionError("constraint search did not cover its assigned block")
    return records, counts


def exhaustive_grid(degree: int, coeff_range: int) -> Iterator[tuple[int, ...]]:
    """Yield every natural-coordinate assignment in deterministic product order.

    This helper supports small-grid tests and controls. Use :func:`search_block`
    for constraint-pruned work.
    """
    if coeff_range < 0:
        raise ValueError("coeff_range must be nonnegative")
    dimension = len(constraint_system(degree)["basis"])
    return itertools.product(range(-coeff_range, coeff_range + 1), repeat=dimension)
