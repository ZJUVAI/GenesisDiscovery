"""One write service for constant records and exchange files."""

from __future__ import annotations

import hashlib
import re
from decimal import Decimal, InvalidOperation
from fractions import Fraction
from pathlib import Path
from typing import Any
from uuid import UUID

from genesis.core.records import canonical_json, digest, loads, now, uid
from genesis.core.store import TABLES, Store
from genesis.core.verify import CHECK_RULE_VERSION, CheckPolicy, CheckResult
from genesis.domains.constants.models import (
    PCF,
    candidate_record,
    definition,
    formula_ids,
    formula_record,
)

FORMAT = "genesis.constants"


def finite(text: Any) -> Decimal:
    if not isinstance(text, str):
        raise ValueError("decimal values must be text")
    try:
        value = Decimal(text)
    except InvalidOperation as error:
        raise ValueError("invalid decimal value") from error
    if not value.is_finite():
        raise ValueError("non-finite decimal value")
    return value


class Repository:
    """Validate definitions, append evidence and read formal records."""

    def __init__(self, path: str | Path, *, readonly: bool = False) -> None:
        self.store = Store(path, self._validate, readonly=readonly)

    def close(self) -> None:
        self.store.close()

    def __enter__(self) -> Repository:
        return self

    def __exit__(self, *args: Any) -> None:
        self.close()

    def _validate(self, kind: str, data: dict[str, Any]) -> None:
        for key, value in data.items():
            if key.endswith("_json"):
                canonical_json(value)
            if key.endswith("_at") and value is not None:
                from datetime import datetime

                if not isinstance(value, str) or not re.fullmatch(
                    r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d{6}Z", value
                ):
                    raise ValueError("invalid UTC timestamp")
                datetime.fromisoformat(value.replace("Z", "+00:00"))
            if (
                key
                in {
                    "working_dps",
                    "requested_dps",
                    "ordinal",
                    "attempt",
                    "definition_version",
                    "generator_version",
                    "rule_version",
                    "byte_size",
                    "depth",
                    "method_version",
                }
                and value is not None
            ) and (type(value) is not int or value < 0 or value > 2**63 - 1):
                raise ValueError(f"invalid integer field: {key}")
            if (
                key
                in {"cpu_seconds", "elapsed_seconds", "residual", "residual_digits", "value_text"}
                and value is not None
            ):
                number = finite(value)
                if key in {"cpu_seconds", "elapsed_seconds", "residual"} and number < 0:
                    raise ValueError("negative magnitude")
        if "id" in data and kind not in {"formula", "candidate", "artifact"}:
            identifier = UUID(data["id"])
            if identifier.version != 4:
                raise ValueError("event identifiers must be UUID4")
        if kind == "artifact":
            if not re.fullmatch(r"sha256:[0-9a-f]{64}", data["id"]):
                raise ValueError("invalid artifact identifier")
            if data["relative_path"] != f"artifacts/sha256/{data['id'][7:]}":
                raise ValueError("invalid artifact path")
        if kind == "formula":
            expected = formula_record(definition(data["definition_json"]))
            if any(
                data[k] != expected[k]
                for k in ("id", "kind", "definition_version", "definition_json")
            ):
                raise ValueError("formula definition or identifier is not canonical")
        if kind == "candidate":
            value = data["statement_json"]
            if not isinstance(value, dict) or set(value) != {"basis", "coefficients"}:
                raise ValueError("invalid statement fields")
            expected = candidate_record(value["basis"], value["coefficients"])
            if any(data[k] != expected[k] for k in ("id", "definition_version", "statement_json")):
                raise ValueError("candidate definition or identifier is not canonical")
            for fid in formula_ids(value):
                self.store.get("formula", id=fid)
        if kind == "run" and digest(data["config_json"]) != data["config_hash"]:
            raise ValueError("config hash mismatch")
        if kind == "numeric_check":
            CheckPolicy.model_validate(data["policy_json"])
            if data["rule"] != "relative_residual" or data["rule_version"] not in (1, 2, 3):
                raise ValueError("unsupported check rule")
        if kind == "numeric_measurement":
            check = self.store.get("numeric_check", id=data["check_id"])
            policy = CheckPolicy.model_validate(check["policy_json"])
            ordinal = data["ordinal"]
            if ordinal not in (0, 1) or data["requested_dps"] != policy.precisions[ordinal]:
                raise ValueError("invalid measurement tier")
            attempts = 2 if check["rule_version"] == 1 else 4
            if data["working_dps"] not in {
                data["requested_dps"] + multiplier * policy.guard_digits
                for multiplier in range(1, attempts + 1)
            }:
                raise ValueError("invalid working precision")
            if data["status"] in {"passed", "failed"}:
                if (
                    data["residual"] is None
                    or data["residual_digits"] is None
                    or data["digits_kind"] != "measured"
                ):
                    raise ValueError("missing residual measurement")
                import mpmath as mp

                with mp.workdps(data["working_dps"]):
                    residual = mp.mpf(data["residual"])
                    digits = mp.mpf(data["residual_digits"])
                    if (
                        residual <= 0
                        or residual > 1
                        or abs(-mp.log10(residual) - digits)
                        > mp.mpf(10) ** (-data["working_dps"] + 8)
                    ):
                        raise ValueError("inconsistent residual digits")
                    if (digits >= data["requested_dps"]) != (data["status"] == "passed"):
                        raise ValueError("incorrect precision status")
            elif (
                data["residual"] is not None
                or data["residual_digits"] is not None
                or data["digits_kind"] is not None
            ):
                raise ValueError("inconclusive check cannot claim measured digits")
        if kind == "evaluation":
            if data["status"] != "passed" or data["value_text"] is None:
                raise ValueError("invalid evaluation result")
            check = self.store.get("numeric_check", id=data["check_id"])
            candidate = self.store.get("candidate", id=check["candidate_id"])
            if data["formula_id"] not in formula_ids(candidate["statement_json"]):
                raise ValueError("evaluation does not belong to this candidate")
        if (
            kind == "origin"
            and data["task_id"] is not None
            and self.store.get("task", id=data["task_id"])["run_id"] != data["run_id"]
        ):
            raise ValueError("origin task belongs to another run")
        if kind == "evidence":
            if data["kind"] == "numeric":
                check = self.store.get("numeric_check", id=data["numeric_check_id"])
                if check["candidate_id"] != data["candidate_id"] or check["status"] != "passed":
                    raise ValueError("numeric evidence requires a passed check of this candidate")
                self.validate_check(check["id"])
            elif data["replay_status"] == "passed":
                raise ValueError("unsupported certificate replay method")
        if kind == "evidence_event":
            if data["level"] != "numeric":
                raise ValueError("this evidence level is not yet supported")
            evidence = self.store.get("evidence", id=data["evidence_id"])
            if evidence["kind"] != "numeric":
                raise ValueError("this evidence level is not yet supported")
            if evidence["candidate_id"] != data["candidate_id"]:
                raise ValueError("evidence belongs to another candidate")
        if kind == "relation":
            event = self.store.get("evidence_event", id=data["evidence_event_id"])
            if event["candidate_id"] != data["candidate_id"] or event["level"] != data["level"]:
                raise ValueError("relation and evidence event differ")
        if kind == "transformation" and data["replay_status"] == "passed":
            from genesis.domains.constants.equivalence import (
                CONDITIONS,
                ScalingCertificate,
                replay_scaling,
            )

            certificate = ScalingCertificate.model_validate(data["parameters_json"])
            if (
                any(
                    data[key] != getattr(certificate, key)
                    for key in ("method", "method_version", "input_formula_id", "output_formula_id")
                )
                or data["conditions_json"] != CONDITIONS
            ):
                raise ValueError("scaling certificate metadata differs")
            source = definition(
                self.store.get("formula", id=data["input_formula_id"])["definition_json"]
            )
            target = definition(
                self.store.get("formula", id=data["output_formula_id"])["definition_json"]
            )
            if not isinstance(source, PCF) or not isinstance(target, PCF):
                raise ValueError("scaling requires two continued fractions")
            replay_scaling(certificate, source, target)
            content = canonical_json(certificate.model_dump()).encode()
            artifact = self.store.get("artifact", id=data["certificate_artifact_id"])
            if artifact["id"] != digest(certificate.model_dump()) or artifact["byte_size"] != len(
                content
            ):
                raise ValueError("scaling certificate artifact differs")

    def validate_check(self, check_id: str) -> None:
        """Check cross-record invariants before a transaction commits."""
        check = self.store.get("numeric_check", id=check_id)
        measurements = self.store.records("numeric_measurement", check_id=check_id)
        if len(measurements) != 2 or {m["ordinal"] for m in measurements} != {0, 1}:
            raise ValueError("a check requires both precision tiers")
        statuses = [m["status"] for m in measurements]
        status = (
            "failed"
            if "failed" in statuses
            else "inconclusive"
            if "inconclusive" in statuses
            else "passed"
        )
        if check["status"] != status:
            raise ValueError("check status differs from its measurements")
        candidate = self.store.get("candidate", id=check["candidate_id"])
        ids = formula_ids(candidate["statement_json"])
        for m in measurements:
            rows = self.store.records("evaluation", check_id=check_id, ordinal=m["ordinal"])
            if m["status"] in {"passed", "failed"} and {r["formula_id"] for r in rows} != ids:
                raise ValueError("missing formula evaluations")
            if any(r["working_dps"] != m["working_dps"] for r in rows):
                raise ValueError("evaluation precision differs from measurement")

    def save_candidate(
        self, formulas: list[dict[str, Any]], candidate: dict[str, Any], origin: dict[str, Any]
    ) -> None:
        if origin["candidate_id"] != candidate["id"]:
            raise ValueError("origin belongs to another candidate")
        with self.store.transaction():
            for formula in formulas:
                self.store.put("formula", formula)
            self.store.put("candidate", candidate)
            for fid in sorted(formula_ids(candidate["statement_json"])):
                self.store.put(
                    "candidate_formula", {"candidate_id": candidate["id"], "formula_id": fid}
                )
            old = self.store.records(
                "origin", candidate_id=candidate["id"], origin_key=origin["origin_key"]
            )
            if not old:
                self.store.put("origin", origin)

    def save_check(
        self, candidate_id: str, run_id: str, policy: CheckPolicy, result: CheckResult
    ) -> str:
        check_id = uid()
        with self.store.transaction():
            self.store.put(
                "numeric_check",
                {
                    "id": check_id,
                    "candidate_id": candidate_id,
                    "run_id": run_id,
                    "rule": "relative_residual",
                    "rule_version": CHECK_RULE_VERSION,
                    "policy_json": policy.model_dump(mode="json"),
                    "status": result.status,
                    "reason_code": None if result.status == "passed" else "see_measurements",
                    "created_at": now(),
                },
            )
            for measurement in result.measurements:
                self.store.put(
                    "numeric_measurement", {"check_id": check_id, **measurement.model_dump()}
                )
            for evaluation in result.evaluations:
                self.store.put("evaluation", {"check_id": check_id, **evaluation.model_dump()})
            self.validate_check(check_id)
            if result.status == "passed":
                evidence_id, event_id = uid(), uid()
                self.store.put(
                    "evidence",
                    {
                        "id": evidence_id,
                        "candidate_id": candidate_id,
                        "kind": "numeric",
                        "numeric_check_id": check_id,
                        "source_id": None,
                        "details_json": {},
                        "artifact_id": None,
                        "replay_status": "passed",
                        "created_at": now(),
                    },
                )
                self.store.put(
                    "evidence_event",
                    {
                        "id": event_id,
                        "candidate_id": candidate_id,
                        "level": "numeric",
                        "evidence_id": evidence_id,
                        "created_at": now(),
                    },
                )
                relation = {
                    "candidate_id": candidate_id,
                    "level": "numeric",
                    "evidence_event_id": event_id,
                    "updated_at": now(),
                }
                if self.store.records("relation", candidate_id=candidate_id):
                    self.store.update(
                        "relation",
                        candidate_id,
                        **{k: v for k, v in relation.items() if k != "candidate_id"},
                    )
                else:
                    self.store.put("relation", relation)
        return check_id

    def save_scaling(self, input_id: str, output_id: str, scale: Fraction) -> str:
        """Replay and append a scaling certificate. Do not change relation evidence."""
        from genesis.domains.constants.equivalence import CONDITIONS, scaling_certificate

        source = definition(self.store.get("formula", id=input_id)["definition_json"])
        target = definition(self.store.get("formula", id=output_id)["definition_json"])
        if not isinstance(source, PCF) or not isinstance(target, PCF):
            raise ValueError("scaling requires two continued fractions")
        certificate = scaling_certificate(source, target, scale)
        identifier = uid()
        with self.store.transaction():
            artifact_id = self.artifact(
                canonical_json(certificate.model_dump()).encode(), "application/json"
            )
            self.store.put(
                "transformation",
                {
                    "id": identifier,
                    "input_formula_id": input_id,
                    "output_formula_id": output_id,
                    "method": certificate.method,
                    "method_version": certificate.method_version,
                    "parameters_json": certificate.model_dump(),
                    "conditions_json": dict(CONDITIONS),
                    "certificate_artifact_id": artifact_id,
                    "replay_status": "passed",
                    "created_at": now(),
                },
            )
        return identifier

    def artifact(self, content: bytes, media_type: str) -> str:
        identifier = "sha256:" + hashlib.sha256(content).hexdigest()
        relative = f"artifacts/sha256/{identifier[7:]}"
        path = self.store.path.parent / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists() and path.read_bytes() != content:
            raise ValueError("artifact content mismatch")
        if not path.exists():
            import os
            import tempfile

            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as file:
                temporary = Path(file.name)
                file.write(content)
            os.replace(temporary, path)
        self.store.put(
            "artifact",
            {
                "id": identifier,
                "relative_path": relative,
                "media_type": media_type,
                "byte_size": len(content),
                "created_at": now(),
            },
        )
        return identifier

    def export(self, path: Path, mode: str = "json") -> None:
        """Export the workspace and its complete reference closure."""
        import shutil

        if path.resolve() == self.store.path.resolve():
            raise ValueError("export must not overwrite the database")
        records = [
            {"type": kind, "data": row} for kind in TABLES for row in self.store.records(kind)
        ]
        if mode == "json":
            content = (
                canonical_json({"format": FORMAT, "schema_version": 1, "records": records}) + "\n"
            )
        elif mode == "jsonl":
            content = "".join(
                canonical_json({"format": FORMAT, "schema_version": 1, **r}) + "\n" for r in records
            )
        else:
            raise ValueError("unsupported export format")
        path.parent.mkdir(parents=True, exist_ok=True)
        for row in self.store.records("artifact"):
            source = self.store.path.parent / row["relative_path"]
            content_bytes = source.read_bytes()
            if hashlib.sha256(content_bytes).hexdigest() != row["id"][7:]:
                raise ValueError("artifact hash mismatch")
            target = path.parent / row["relative_path"]
            if source.resolve() != target.resolve():
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, target)
        path.write_text(content, encoding="utf-8")

    def import_file(self, path: Path) -> None:
        """Import an entire checked document atomically, independent of record order."""
        text = path.read_text(encoding="utf-8")
        try:
            document = loads(text)
        except ValueError:
            documents = [loads(line) for line in text.splitlines() if line.strip()]
        else:
            documents = [document]
        records = []
        for document in documents:
            if (
                not isinstance(document, dict)
                or document.get("format") != FORMAT
                or type(document.get("schema_version")) is not int
                or document["schema_version"] != 1
            ):
                raise ValueError("unsupported exchange format or version")
            if set(document) == {"format", "schema_version", "records"}:
                if len(documents) != 1 or not isinstance(document["records"], list):
                    raise ValueError("invalid exchange document")
                records.extend(document["records"])
            elif set(document) == {"format", "schema_version", "type", "data"}:
                records.append({"type": document["type"], "data": document["data"]})
            else:
                raise ValueError("invalid exchange envelope")
        if not isinstance(records, list) or any(
            not isinstance(r, dict)
            or set(r) != {"type", "data"}
            or not isinstance(r["type"], str)
            or r["type"] not in TABLES
            or not isinstance(r["data"], dict)
            for r in records
        ):
            raise ValueError("invalid exchange record")
        # Check every referenced file before changing database records.
        artifacts: dict[str, bytes] = {}
        for record in records:
            if record["type"] == "artifact":
                data = record["data"]
                self._validate("artifact", data)
                source = (path.parent / data["relative_path"]).resolve()
                if not source.is_relative_to(path.parent.resolve()):
                    raise ValueError("artifact is outside the exchange folder")
                content = source.read_bytes()
                if (
                    len(content) != data["byte_size"]
                    or "sha256:" + hashlib.sha256(content).hexdigest() != data["id"]
                ):
                    raise ValueError("artifact checksum mismatch")
                artifacts[data["id"]] = content
        with self.store.transaction():
            for kind in TABLES:
                for index, record in enumerate(records):
                    if record["type"] == kind:
                        try:
                            self.store.put(kind, record["data"])
                        except (ValueError, KeyError, TypeError) as error:
                            raise ValueError(f"record {index} ({kind}): {error}") from error
            for check in self.store.records("numeric_check"):
                self.validate_check(check["id"])
            for candidate in self.store.records("candidate"):
                linked = {
                    r["formula_id"]
                    for r in self.store.records("candidate_formula", candidate_id=candidate["id"])
                }
                if linked != formula_ids(candidate["statement_json"]):
                    raise ValueError("candidate formula references are incomplete")
            for row in self.store.records("artifact"):
                if row["id"] in artifacts:
                    self.artifact(artifacts[row["id"]], row["media_type"])

            if records and not any(r["type"] == "run" for r in records):
                self._record_import(path, records)

    def _record_import(self, path: Path, records: list[dict[str, Any]]) -> None:
        from genesis.domains.constants.experiment import new_run

        file_hash = "sha256:" + hashlib.sha256(path.read_bytes()).hexdigest()
        if any(r["config_json"].get("input_hash") == file_hash for r in self.store.records("run")):
            return
        run_id = new_run(
            self,
            {"name": "import", "purpose": "import", "input_hash": file_hash},
            Path(__file__).resolve().parents[4],
        )
        artifact_id = self.artifact(path.read_bytes(), "application/json")
        source_id = uid()
        self.store.put(
            "source",
            {
                "id": source_id,
                "kind": "import",
                "title": path.name,
                "url": None,
                "accessed_at": now(),
                "artifact_id": artifact_id,
                "created_at": now(),
            },
        )
        for record in records:
            if record["type"] == "candidate":
                candidate_id = record["data"]["id"]
                self.store.put(
                    "origin",
                    {
                        "id": uid(),
                        "candidate_id": candidate_id,
                        "run_id": run_id,
                        "task_id": None,
                        "origin_key": f"{file_hash}:{candidate_id}",
                        "source_id": source_id,
                        "input_json": {"input_hash": file_hash},
                        "created_at": now(),
                    },
                )
        self.store.update("run", run_id, status="completed", finished_at=now())
