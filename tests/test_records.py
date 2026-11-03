"""Record identity, exchange and evidence invariants."""

from __future__ import annotations

import json
import sqlite3
from pathlib import Path
from typing import Any

import pytest

from genesis.core.records import canonical_json, digest, loads, now, uid
from genesis.core.verify import CheckPolicy
from genesis.domains.constants.config import ExperimentConfig, Relations
from genesis.domains.constants.experiment import new_run
from genesis.domains.constants.models import (
    PCF,
    Expression,
    Rational,
    atom,
    candidate_record,
    formula_record,
)
from genesis.domains.constants.pipeline import verify_candidate
from genesis.domains.constants.repository import Repository

ROOT = Path(__file__).resolve().parents[1]


@pytest.fixture
def repository(tmp_path: Path):  # type: ignore[no-untyped-def]
    with Repository(tmp_path / "workspace" / "discovery.sqlite") as repo:
        yield repo


def save_example(repo: Repository, wrong: bool = False) -> tuple[str, dict[str, Any]]:
    config = ExperimentConfig(name="fixture", generator=Relations(basis=["zeta(2)", "pi^2"]))
    run_id = new_run(repo, config.model_dump(mode="json"), ROOT)
    formulas = [formula_record(Expression(text=t)) for t in ("atan(1/2)", "atan(1/3)", "pi")]
    candidate = candidate_record(
        [atom(f["id"]) for f in formulas], ["4", "4", "-2" if wrong else "-1"]
    )
    origin = {
        "id": uid(),
        "candidate_id": candidate["id"],
        "run_id": run_id,
        "task_id": None,
        "origin_key": run_id,
        "source_id": None,
        "input_json": {"text": "input"},
        "created_at": now(),
    }
    repo.save_candidate(formulas, candidate, origin)
    return run_id, candidate


def test_stable_identity_and_large_integer() -> None:
    f = formula_record(PCF(a=[str(10**100), "0"], b=["1"]))
    assert f["definition_json"]["a"] == [str(10**100)]
    assert f["id"] == formula_record(PCF(a=[str(10**100)], b=["1"]))["id"]
    assert loads(canonical_json(f)) == f
    x, y = atom(f["id"]), {"op": "integer", "value": "1"}
    a = candidate_record([x, y], ["2", "-4"])
    b = candidate_record([y, x, x], ["8", "-2", "-2"])
    assert a["id"] == b["id"]
    assert candidate_record([x, y], ["2", "-5"])["id"] != a["id"]


@pytest.mark.parametrize("value", ["+1", "01", "-0", "1.0"])
def test_invalid_exact_integer(value: str) -> None:
    with pytest.raises(ValueError):
        PCF(a=[value], b=["1"])


def test_invalid_rational_and_json() -> None:
    with pytest.raises(ValueError):
        Rational(numerator="2", denominator="4")
    for text in ('{"a":1,"a":2}', '{"x":NaN}'):
        with pytest.raises(ValueError):
            loads(text)
    with pytest.raises(ValueError):
        canonical_json({"x": 1.2})


def test_multiple_origins_and_checks(repository: Repository) -> None:
    run_id, candidate = save_example(repository)
    _, same = save_example(repository)
    assert same["id"] == candidate["id"]
    assert len(repository.store.records("candidate")) == 1
    assert len(repository.store.records("origin")) == 2
    formulas = {f["id"]: f for f in repository.store.records("formula")}
    for _ in range(2):
        result = verify_candidate(candidate, formulas, CheckPolicy())
        assert result.status == "passed"
        repository.save_check(candidate["id"], run_id, CheckPolicy(), result)
    assert len(repository.store.records("numeric_check")) == 2
    assert len(repository.store.records("evidence_event")) == 2
    assert repository.store.get("relation", candidate_id=candidate["id"])["level"] == "numeric"


def test_failed_check_has_no_level(repository: Repository) -> None:
    run_id, candidate = save_example(repository, wrong=True)
    formulas = {f["id"]: f for f in repository.store.records("formula")}
    result = verify_candidate(candidate, formulas, CheckPolicy())
    assert result.status == "failed"
    repository.save_check(candidate["id"], run_id, CheckPolicy(), result)
    assert len(repository.store.records("numeric_check")) == 1
    assert repository.store.records("relation") == []


def test_check_transaction_rolls_back(repository: Repository) -> None:
    run_id, candidate = save_example(repository)
    formulas = {f["id"]: f for f in repository.store.records("formula")}
    result = verify_candidate(candidate, formulas, CheckPolicy())
    result.evaluations.clear()
    with pytest.raises(ValueError, match="missing formula evaluations"):
        repository.save_check(candidate["id"], run_id, CheckPolicy(), result)
    assert repository.store.records("numeric_check") == []
    assert repository.store.records("numeric_measurement") == []


@pytest.mark.parametrize("mode", ["json", "jsonl"])
def test_exchange_roundtrip(repository: Repository, tmp_path: Path, mode: str) -> None:
    run_id, candidate = save_example(repository)
    result = verify_candidate(
        candidate, {f["id"]: f for f in repository.store.records("formula")}, CheckPolicy()
    )
    repository.save_check(candidate["id"], run_id, CheckPolicy(), result)
    repository.store.put("formula", formula_record(PCF(a=[str(10**100)], b=["1"])))
    output = tmp_path / "exchange" / f"data.{mode}"
    repository.export(output, mode)
    with Repository(tmp_path / "other" / "discovery.sqlite") as other:
        other.import_file(output)
        other.import_file(output)
        from genesis.core.store import TABLES

        for kind in TABLES:
            assert other.store.records(kind) == repository.store.records(kind), kind
        artifact = other.store.records("artifact")[0]
        assert (other.store.path.parent / artifact["relative_path"]).exists()


def test_import_rejects_unknown_version_and_dangling_reference(
    repository: Repository, tmp_path: Path
) -> None:
    output = tmp_path / "bad.json"
    for document in (
        {"format": "genesis.constants", "schema_version": 2, "records": []},
        {
            "format": "genesis.constants",
            "schema_version": 1,
            "records": [
                {
                    "type": "candidate_formula",
                    "data": {"candidate_id": "missing", "formula_id": "missing"},
                }
            ],
        },
    ):
        output.write_text(json.dumps(document))
        with pytest.raises((ValueError, sqlite3.IntegrityError)):
            repository.import_file(output)
    assert repository.store.records("candidate_formula") == []


def test_rejects_fake_evidence(repository: Repository) -> None:
    _, candidate = save_example(repository)
    with pytest.raises(ValueError, match="not yet supported"):
        repository.store.put(
            "evidence_event",
            {
                "id": uid(),
                "candidate_id": candidate["id"],
                "level": "proved",
                "evidence_id": "missing",
                "created_at": now(),
            },
        )


def test_old_store_is_not_modified(tmp_path: Path) -> None:
    path = tmp_path / "old.sqlite"
    with sqlite3.connect(path) as db:
        db.execute("CREATE TABLE old_data (x INTEGER)")
    before = path.read_bytes()
    with pytest.raises(ValueError, match="unsupported database"):
        Repository(path)
    assert path.read_bytes() == before


def test_definition_hash_is_checked(repository: Repository) -> None:
    f = formula_record(Expression(text="pi"))
    f["id"] = digest("false")
    with pytest.raises(ValueError, match="not canonical"):
        repository.store.put("formula", f)


def test_single_line_jsonl_records_import_source(repository: Repository, tmp_path: Path) -> None:
    formula = formula_record(PCF(a=[str(10**100)], b=["1"]))
    output = tmp_path / "one.jsonl"
    output.write_text(
        canonical_json(
            {"format": "genesis.constants", "schema_version": 1, "type": "formula", "data": formula}
        )
        + "\n"
    )
    repository.import_file(output)
    repository.import_file(output)
    assert repository.store.get("formula", id=formula["id"]) == formula
    assert len(repository.store.records("run")) == 1
    assert repository.store.records("run")[0]["config_json"]["purpose"] == "import"
    assert len(repository.store.records("source")) == 1


def test_dictionary_hint_does_not_set_known(repository: Repository, tmp_path: Path) -> None:
    from genesis.domains.constants.known import lookup_hints

    run_id = new_run(repository, {"name": "fixture"}, ROOT)
    f = formula_record(PCF(a=["1"], b=["1"]))
    phi = formula_record(Expression(text="phi"))
    candidate = candidate_record(
        [atom(f["id"]), atom(phi["id"]), {"op": "integer", "value": "1"}], ["1", "-1", "1"]
    )
    repository.save_candidate(
        [f, phi],
        candidate,
        {
            "id": uid(),
            "candidate_id": candidate["id"],
            "run_id": run_id,
            "task_id": None,
            "origin_key": "hint",
            "source_id": None,
            "input_json": {},
            "created_at": now(),
        },
    )
    dictionary = tmp_path / "dictionary.txt"
    dictionary.write_text("[()->phi, 1, 1]")
    hints = lookup_hints(candidate["id"], repository, dictionary, kmax=0, pmin=0, pmax=0)
    assert hints and hints[0]["conclusion"] == "possible_match"
    assert repository.store.records("relation") == []
    assert repository.store.records("evidence")[0]["replay_status"] == "unverified"


def test_database_cannot_be_export_target(repository: Repository) -> None:
    with pytest.raises(ValueError, match="overwrite"):
        repository.export(repository.store.path)


def test_readonly_connection_cannot_write(repository: Repository) -> None:
    with (
        Repository(repository.store.path, readonly=True) as readonly,
        pytest.raises(sqlite3.OperationalError),
    ):
        readonly.store.put("formula", formula_record(Expression(text="pi")))


def test_all_numeric_rule_histories_roundtrip(repository: Repository, tmp_path: Path) -> None:
    run_id, candidate = save_example(repository)
    result = verify_candidate(
        candidate, {f["id"]: f for f in repository.store.records("formula")}, CheckPolicy()
    )
    check_id = repository.save_check(candidate["id"], run_id, CheckPolicy(), result)
    check = repository.store.get("numeric_check", id=check_id)
    assert check["rule_version"] == 3
    # Earlier rules use these same precision tiers and the first two guard retries.
    for version in (1, 2):
        old_id = uid()
        with repository.store.transaction():
            repository.store.put("numeric_check", {**check, "id": old_id, "rule_version": version})
            for kind in ("numeric_measurement", "evaluation"):
                for record in repository.store.records(kind, check_id=check_id):
                    repository.store.put(kind, {**record, "check_id": old_id})
            repository.validate_check(old_id)
    before = repository.store.records("numeric_check")
    output = tmp_path / "history" / "data.jsonl"
    repository.export(output, "jsonl")
    with Repository(tmp_path / "history-copy" / "discovery.sqlite") as other:
        other.import_file(output)
        assert other.store.records("numeric_check") == before
        assert {row["rule_version"] for row in before} == {1, 2, 3}
