"""Exact certificates for a constant scale of continued-fraction coefficients."""

from __future__ import annotations

from fractions import Fraction
from typing import Literal

from genesis.domains.constants.models import PCF, Model, Rational, formula_record, rational_value


def _rational(value: Fraction) -> Rational:
    return Rational(numerator=str(value.numerator), denominator=str(value.denominator))


class ScalingCertificate(Model):
    """Certify y = scale*x + offset for every finite convergent.

    With zero start values, the recurrence gives Q'_N = scale^N Q_N
    and P'_N = scale^(N+1) P_N. A nonzero scale preserves zero
    denominators and convergence to finite limits. Start values give offset.
    This certificate does not prove convergence or an equation with a target.
    """

    method: Literal["pcf_constant_scaling"] = "pcf_constant_scaling"
    method_version: Literal[1] = 1
    input_formula_id: str
    output_formula_id: str
    scale: Rational
    offset: Rational


CONDITIONS = {"input_finite_limit": "required", "scale_nonzero": True}


def replay_scaling(certificate: ScalingCertificate, source: PCF, target: PCF) -> None:
    """Replay all coefficient identities exactly; reject a changed map or formula."""
    if (
        formula_record(source)["id"] != certificate.input_formula_id
        or formula_record(target)["id"] != certificate.output_formula_id
    ):
        raise ValueError("scaling certificate refers to different formulas")
    scale = rational_value(certificate.scale)
    if not scale:
        raise ValueError("scaling requires a nonzero scale")
    a, b = source.polynomials()
    c, d = target.polynomials()
    if tuple(scale * scale * v for v in a) != c or tuple(scale * v for v in b) != d:
        raise ValueError("scaling coefficient identity failed")
    if rational_value(certificate.offset) != rational_value(target.b0) - scale * rational_value(
        source.b0
    ):
        raise ValueError("scaling value map failed")


def scaling_certificate(source: PCF, target: PCF, scale: Fraction) -> ScalingCertificate:
    """Build and replay a certificate, including the affine map for start values."""
    certificate = ScalingCertificate(
        input_formula_id=formula_record(source)["id"],
        output_formula_id=formula_record(target)["id"],
        scale=_rational(scale),
        offset=_rational(rational_value(target.b0) - scale * rational_value(source.b0)),
    )
    replay_scaling(certificate, source, target)
    return certificate
