"""Fresh evaluation of fixed integer relations at stated precisions."""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field
from decimal import Decimal
from typing import Any, Literal

import mpmath as mp
from mpmath import mpf
from pydantic import BaseModel, ConfigDict, Field, model_validator

CHECK_RULE_VERSION = 3
CheckStatus = Literal["passed", "failed", "inconclusive"]


class CheckPolicy(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    precisions: tuple[int, int] = (200, 400)
    guard_digits: int = Field(default=30, ge=30, le=1000)
    max_depth: int = Field(default=12_000, ge=64, le=1_000_000)

    def model_post_init(self, context: Any) -> None:
        if self.precisions != (200, 400):
            raise ValueError("numeric checks require 200 and 400 digit checks")


@dataclass
class Evaluation:
    value: mpf
    details: dict[str, Any] = field(default_factory=dict)


class Measurement(BaseModel):
    """One precision tier. Incomplete tiers cannot contain measured digits."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    ordinal: Literal[0, 1]
    requested_dps: int
    working_dps: int
    residual: str | None = None
    residual_digits: str | None = None
    digits_kind: Literal["measured"] | None = None
    status: CheckStatus = "inconclusive"
    reason_code: str | None = "not_evaluated"

    @model_validator(mode="after")
    def valid_state(self) -> Measurement:
        if self.requested_dps != (200, 400)[self.ordinal] or self.working_dps < self.requested_dps:
            raise ValueError("invalid precision tier")
        if self.status == "inconclusive":
            if any(v is not None for v in (self.residual, self.residual_digits, self.digits_kind)):
                raise ValueError("inconclusive tier cannot contain measurements")
            if not self.reason_code:
                raise ValueError("inconclusive tier requires a reason")
        else:
            if (
                self.residual is None
                or self.residual_digits is None
                or self.digits_kind != "measured"
            ):
                raise ValueError("missing residual measurement")
            residual, digits = Decimal(self.residual), Decimal(self.residual_digits)
            if not residual.is_finite() or not digits.is_finite() or not 0 < residual <= 1:
                raise ValueError("invalid residual measurement")
            if (digits >= self.requested_dps) != (self.status == "passed"):
                raise ValueError("incorrect precision status")
        return self


class EvaluationRecord(BaseModel):
    """A formula value retained for one precision tier."""

    model_config = ConfigDict(extra="forbid", frozen=True)
    ordinal: Literal[0, 1]
    formula_id: str
    value_text: str
    working_dps: int
    depth: int | None
    diagnostics_json: dict[str, Any]
    status: Literal["passed"] = "passed"


@dataclass
class CheckResult:
    status: CheckStatus
    measurements: list[Measurement]
    evaluations: list[EvaluationRecord]


def verify(
    builder: Callable[[int], tuple[list[mpf], dict[str, Evaluation]]],
    coefficients: list[int],
    policy: CheckPolicy,
) -> CheckResult:
    """Measure both precision tiers; never infer digits from requested precision."""
    if not coefficients or not any(coefficients):
        raise ValueError("zero relation")
    measurements: list[Measurement] = []
    evaluations: list[EvaluationRecord] = []
    for ordinal in (0, 1):
        requested = policy.precisions[ordinal]
        measurement = Measurement(
            ordinal=ordinal,
            requested_dps=requested,
            working_dps=requested + policy.guard_digits,
        )
        for multiplier in range(1, 5):
            # Extra retries resolve rounded zeros. A measured failure retains the
            # original two-attempt limit; acceptance thresholds do not change.
            if multiplier > 2 and measurement.reason_code != "residual_rounded_to_zero":
                break
            extra = multiplier * policy.guard_digits
            working = requested + extra
            evaluations = [e for e in evaluations if e.ordinal != ordinal]
            try:
                with mp.workdps(working):
                    values, records = builder(working)
                    if len(values) != len(coefficients):
                        raise ValueError("basis length mismatch")
                    if any(not mp.isfinite(v) for v in values):
                        raise ArithmeticError("non_finite_value")
                    terms = [c * v for c, v in zip(coefficients, values, strict=True)]
                    size = mp.fsum(abs(v) for v in terms)
                    if size == 0:
                        raise ArithmeticError("zero_scale")
                    residual = abs(mp.fsum(terms)) / size
                    for fid, record in records.items():
                        evaluations.append(
                            EvaluationRecord(
                                ordinal=ordinal,
                                formula_id=fid,
                                value_text=mp.nstr(record.value, working),
                                working_dps=working,
                                depth=record.details.get("depth"),
                                diagnostics_json={
                                    k: v for k, v in record.details.items() if k != "depth"
                                },
                            )
                        )
                    if not mp.isfinite(residual):
                        raise ArithmeticError("non_finite_residual")
                    if residual == 0:
                        measurement = Measurement(
                            ordinal=ordinal,
                            requested_dps=requested,
                            working_dps=working,
                            reason_code="residual_rounded_to_zero",
                        )
                        continue
                    digits = -mp.log10(residual)
                    measurement = Measurement(
                        ordinal=ordinal,
                        requested_dps=requested,
                        working_dps=working,
                        residual=mp.nstr(residual, working),
                        residual_digits=mp.nstr(digits, working),
                        digits_kind="measured",
                        status="passed" if digits >= requested else "failed",
                        reason_code=None if digits >= requested else "insufficient_digits",
                    )
                    if digits >= requested:
                        break
            except (ArithmeticError, ValueError, TypeError) as error:
                evaluations = [e for e in evaluations if e.ordinal != ordinal]
                measurement = Measurement(
                    ordinal=ordinal,
                    requested_dps=requested,
                    working_dps=working,
                    reason_code=str(error) or type(error).__name__,
                )
                break
        measurements.append(measurement)
    statuses = [m.status for m in measurements]
    status: CheckStatus = (
        "failed"
        if "failed" in statuses
        else "inconclusive"
        if "inconclusive" in statuses
        else "passed"
    )
    return CheckResult(status, measurements, evaluations)
