"""Exact scaling maps, tamper rejection, storage and exchange replay."""

from fractions import Fraction
from pathlib import Path

import pytest

from genesis.core.records import canonical_json, digest, loads, uid
from genesis.domains.constants.equivalence import (
    ScalingCertificate,
    replay_scaling,
    scaling_certificate,
)
from genesis.domains.constants.models import PCF, Rational, formula_record
from genesis.domains.constants.pcf import convergents
from genesis.domains.constants.repository import Repository


@pytest.mark.parametrize("scale", [Fraction(2), Fraction(-3), Fraction(1, 2)])
def test_scaling_maps_exact_convergents_and_start_values(scale: Fraction) -> None:
    source = PCF(a=["4", "8"], b=["2", "4"], b0=Rational(numerator="1", denominator="3"))
    target = PCF(
        a=[str(int(scale * scale * c)) for c in (4, 8)],
        b=[str(int(scale * c)) for c in (2, 4)],
        b0=Rational(numerator="-2", denominator="5"),
    )
    certificate = scaling_certificate(source, target, scale)
    replay_scaling(
        ScalingCertificate.model_validate(loads(canonical_json(certificate.model_dump()))),
        source,
        target,
    )
    left = convergents(*source.polynomials(), (1, 2, 7, 13))
    right = convergents(*target.polynomials(), (1, 2, 7, 13))
    offset = Fraction(certificate.offset.numerator) / int(certificate.offset.denominator)
    for depth in left:
        x = Fraction(*left[depth]) + Fraction(1, 3)
        y = Fraction(*right[depth]) - Fraction(2, 5)
        assert y == scale * x + offset


def test_scaling_rejects_wrong_coefficients_map_and_zero_scale() -> None:
    source, target = PCF(a=["1"], b=["1"]), PCF(a=["4"], b=["2"])
    certificate = scaling_certificate(source, target, Fraction(2))
    with pytest.raises(ValueError, match="coefficient identity"):
        scaling_certificate(source, PCF(a=["4"], b=["3"]), Fraction(2))
    with pytest.raises(ValueError, match="nonzero"):
        scaling_certificate(source, PCF(a=["0"], b=["0"]), Fraction(0))
    changed = ScalingCertificate.model_validate(
        {**certificate.model_dump(), "offset": {"numerator": "1", "denominator": "1"}}
    )
    with pytest.raises(ValueError, match="value map"):
        replay_scaling(changed, source, target)
    with pytest.raises(ValueError, match="different formulas"):
        replay_scaling(certificate, target, source)


def test_scaling_storage_exchange_and_tamper_rejection(tmp_path: Path) -> None:
    with Repository(tmp_path / "work" / "discovery.sqlite") as repo:
        source, target = (formula_record(PCF(a=[a], b=[b])) for a, b in (("1", "1"), ("4", "2")))
        for formula in (source, target):
            repo.store.put("formula", formula)
        identifier = repo.save_scaling(source["id"], target["id"], Fraction(2))
        original = repo.store.get("transformation", id=identifier)
        assert original["replay_status"] == "passed"
        assert repo.store.records("relation") == []
        altered = {**original, "id": uid(), "conditions_json": {}}
        with pytest.raises(ValueError, match="metadata"):
            repo.store.put("transformation", altered)
        altered = {**original, "id": uid(), "certificate_artifact_id": digest("wrong")}
        with pytest.raises(ValueError):
            repo.store.put("transformation", altered)
        for mode in ("json", "jsonl"):
            output = tmp_path / mode / f"data.{mode}"
            repo.export(output, mode)
            with Repository(tmp_path / mode / "imported" / "discovery.sqlite") as other:
                other.import_file(output)
                assert other.store.get("transformation", id=identifier) == original
                assert other.store.records("relation") == []
