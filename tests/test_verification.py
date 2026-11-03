"""High precision evidence and original-formula regression tests."""

from decimal import Decimal

import mpmath as mp
import pytest

from genesis.core.verify import CheckPolicy, Measurement, verify
from genesis.domains.constants.models import PCF, Expression, atom, candidate_record, formula_record
from genesis.domains.constants.pipeline import evaluate_formula, verify_candidate


def test_golden_ratio_original_formula() -> None:
    x = formula_record(PCF(a=["1"], b=["1"]))
    phi = formula_record(Expression(text="phi"))
    candidate = candidate_record(
        [atom(x["id"]), atom(phi["id"]), {"op": "integer", "value": "1"}], ["1", "-1", "1"]
    )
    result = verify_candidate(candidate, {f["id"]: f for f in (x, phi)}, CheckPolicy())
    assert result.status == "passed"
    assert [m.requested_dps for m in result.measurements] == [200, 400]
    assert all(
        m.residual_digits is not None and Decimal(m.residual_digits) >= m.requested_dps
        for m in result.measurements
    )
    assert all(
        e.diagnostics_json["error_bound"] == "exact_convergent_bracket"
        for e in result.evaluations
        if e.formula_id == x["id"]
    )
    assert all(
        e.diagnostics_json["error_bound"] == "not_proved"
        for e in result.evaluations
        if e.formula_id == phi["id"]
    )


def test_scaling_does_not_reuse_original_relation() -> None:
    x = formula_record(PCF(a=["4"], b=["2"]))
    phi = formula_record(Expression(text="phi"))
    formulas = {f["id"]: f for f in (x, phi)}
    wrong = candidate_record(
        [atom(x["id"]), atom(phi["id"]), {"op": "integer", "value": "1"}], ["1", "-1", "1"]
    )
    right = candidate_record(
        [atom(x["id"]), atom(phi["id"]), {"op": "integer", "value": "1"}], ["1", "-2", "2"]
    )
    assert verify_candidate(wrong, formulas, CheckPolicy()).status == "failed"
    assert verify_candidate(right, formulas, CheckPolicy()).status == "passed"


def test_zero_residual_is_inconclusive() -> None:
    calls = []

    def builder(dps):  # type: ignore[no-untyped-def]
        calls.append(dps)
        return [mp.mpf(1), mp.mpf(1)], {}

    result = verify(builder, [1, -1], CheckPolicy())
    assert result.status == "inconclusive"
    assert calls == [230, 260, 290, 320, 430, 460, 490, 520]
    assert all(m.residual_digits is None for m in result.measurements)


def test_rounded_zero_is_measured_at_higher_precision() -> None:
    calls = []

    def builder(dps):  # type: ignore[no-untyped-def]
        calls.append(dps)
        exponent = 275 if dps < 400 else 475
        return [mp.mpf(1), 1 + mp.mpf(10) ** -exponent], {}

    result = verify(builder, [1, -1], CheckPolicy())
    assert result.status == "passed"
    assert calls == [230, 260, 290, 430, 460, 490]
    assert all(m.digits_kind == "measured" for m in result.measurements)
    assert all(m.residual is not None and Decimal(m.residual) > 0 for m in result.measurements)
    assert Decimal(result.measurements[0].residual_digits or "0") > 275
    assert Decimal(result.measurements[1].residual_digits or "0") > 475


@pytest.mark.parametrize(
    "values,reason", [(["nan", "1"], "non_finite_value"), (["0", "0"], "zero_scale")]
)
def test_invalid_numeric_values(values: list[str], reason: str) -> None:
    result = verify(lambda _: ([mp.mpf(v) for v in values], {}), [1, -1], CheckPolicy())
    assert result.status == "inconclusive"
    assert all(m.reason_code == reason for m in result.measurements)


def test_zero_vector_is_rejected() -> None:
    with pytest.raises(ValueError, match="zero relation"):
        verify(lambda _: ([], {}), [0, 0], CheckPolicy())


def test_depth_limit_and_termination() -> None:
    x = formula_record(PCF(a=["1"], b=["1"]))
    with pytest.raises(ArithmeticError, match="depth_limit"):
        evaluate_formula(x, 400, 64)
    x = formula_record(PCF(a=["0", "-1", "1"], b=["1"]))
    with pytest.raises(ArithmeticError, match="terminating_numerator"):
        evaluate_formula(x, 50, 128)


def test_precision_retry_failure_keeps_consistent_evaluations() -> None:
    from genesis.core.verify import Evaluation

    def builder(dps):  # type: ignore[no-untyped-def]
        if dps in (260, 460):
            raise ArithmeticError("depth_limit")
        return [mp.mpf(1), mp.mpf(2)], {"test": Evaluation(mp.mpf(1))}

    result = verify(builder, [1, -1], CheckPolicy())
    assert result.status == "inconclusive"
    assert result.evaluations == []
    assert all(m.reason_code == "depth_limit" for m in result.measurements)


@pytest.mark.parametrize("digits", [199, 399])
def test_false_near_relation_is_rejected(digits: int) -> None:
    # Use the same false equation at both tiers. It is close to a threshold.
    def builder(dps: int):  # type: ignore[no-untyped-def]
        return [mp.mpf(1), 1 + mp.mpf(10) ** -digits], {}

    result = verify(builder, [1, -1], CheckPolicy())
    assert result.status == "failed"
    assert result.measurements[1].status == "failed"
    if digits == 199:
        assert result.measurements[0].status == "failed"


def test_large_cancellation_keeps_measured_residual() -> None:
    def builder(dps: int):  # type: ignore[no-untyped-def]
        return [mp.mpf(10) ** 150, -(mp.mpf(10) ** 150), mp.mpf(1)], {}

    result = verify(builder, [1, 1, 1], CheckPolicy())
    assert result.status == "failed"
    assert all(
        m.residual_digits is not None and 150 < Decimal(m.residual_digits) < 151
        for m in result.measurements
    )


def test_typed_measurement_rejects_inconsistent_state() -> None:
    with pytest.raises(ValueError, match="inconclusive tier"):
        Measurement(ordinal=0, requested_dps=200, working_dps=230, residual="1e-220")
    with pytest.raises(ValueError, match="missing residual"):
        Measurement(ordinal=0, requested_dps=200, working_dps=230, status="passed")


def test_constant_interval_with_large_coefficients() -> None:
    from fractions import Fraction

    x = formula_record(PCF(a=["1"], b=[str(10**100)]))
    result = evaluate_formula(x, 60, 128)
    bounds = result.details["enclosure"]
    lower, upper = (
        Fraction(int(bounds[key]["numerator"]), int(bounds[key]["denominator"]))
        for key in ("lower", "upper")
    )
    assert 0 <= lower < upper
    assert lower * lower + 10**100 * lower - 1 <= 0
    assert upper * upper + 10**100 * upper - 1 >= 0
