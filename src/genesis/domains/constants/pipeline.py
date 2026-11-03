"""Constant evaluation and fixed-relation replay."""

from __future__ import annotations

from typing import Any

import mpmath as mp

from genesis.core.numeric import evaluate
from genesis.core.verify import CheckPolicy, CheckResult, Evaluation, verify
from genesis.domains.constants import pcf
from genesis.domains.constants.models import Expression, definition, formula_ids, rational_value


def evaluate_formula(record: dict[str, Any], precision: int, max_depth: int) -> Evaluation:
    """Evaluate one formula and return its convergence diagnostics."""
    value = definition(record["definition_json"])
    if isinstance(value, Expression):
        return Evaluation(
            evaluate(value.text, precision), {"method": "mpmath", "error_bound": "not_proved"}
        )
    a, b = value.polynomials()
    evaluated = pcf.value(a, b, precision, max_depth)
    if evaluated is None:
        raise ArithmeticError("depth_limit")
    number, depth = evaluated
    with mp.workdps(precision):
        offset = rational_value(value.b0)
        number += mp.mpf(offset.numerator) / offset.denominator
    delta = pcf.irrationality_delta(a, b)
    enclosure = pcf.constant_enclosure(a, b, depth, decimal_places=precision + 10)
    bounds = None
    if enclosure is not None:
        bounds = {
            name: {"numerator": str(endpoint.numerator), "denominator": str(endpoint.denominator)}
            for name, endpoint in zip(
                ("lower", "upper"), (v + offset for v in enclosure), strict=True
            )
        }
    return Evaluation(
        number,
        {
            "depth": depth,
            "method": "exact_convergents",
            "error_bound": "exact_convergent_bracket" if bounds is not None else "not_proved",
            "enclosure": bounds,
            "convergence_check": "half_and_adjacent_depth_v1",
            "delta_estimate": None if delta is None else str(delta),
        },
    )


def verify_candidate(
    candidate: dict[str, Any], formulas: dict[str, dict[str, Any]], policy: CheckPolicy
) -> CheckResult:
    """Re-evaluate the original formulas; no equivalence rewrite is applied."""
    statement = candidate["statement_json"]
    ids = formula_ids(statement)

    def builder(precision: int) -> tuple[list[mp.mpf], dict[str, Evaluation]]:
        records = {
            fid: evaluate_formula(formulas[fid], precision, policy.max_depth) for fid in sorted(ids)
        }
        basis = []
        for term in statement["basis"]:
            value = mp.mpf(1)
            for atom in term["args"] if term["op"] == "product" else [term]:
                value *= (
                    records[atom["id"]].value if atom["op"] == "formula" else int(atom["value"])
                )
            basis.append(value)
        return basis, records

    return verify(builder, list(map(int, statement["coefficients"])), policy)
