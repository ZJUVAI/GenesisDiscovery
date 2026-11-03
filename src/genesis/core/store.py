"""Versioned SQLite records. Domain services validate mathematical definitions."""

from __future__ import annotations

import contextlib
import json
import sqlite3
from collections.abc import Callable, Iterator
from pathlib import Path
from typing import Any

from genesis.core.records import canonical_json, uid

# Type names are also the JSON exchange record names.
TABLES: dict[str, tuple[str, dict[str, str], tuple[str, ...]]] = {
    "artifact": (
        "artifacts",
        {
            "id": "TEXT PRIMARY KEY",
            "relative_path": "TEXT NOT NULL",
            "media_type": "TEXT NOT NULL",
            "byte_size": "INTEGER NOT NULL CHECK(byte_size>=0)",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "source": (
        "sources",
        {
            "id": "TEXT PRIMARY KEY",
            "kind": "TEXT NOT NULL",
            "title": "TEXT NOT NULL",
            "url": "TEXT",
            "accessed_at": "TEXT",
            "artifact_id": "TEXT REFERENCES artifacts(id)",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "run": (
        "runs",
        {
            "id": "TEXT PRIMARY KEY",
            "config_json": "TEXT NOT NULL",
            "config_hash": "TEXT NOT NULL",
            "code_artifact_id": "TEXT NOT NULL REFERENCES artifacts(id)",
            "lock_hash": "TEXT NOT NULL",
            "status": (
                "TEXT NOT NULL CHECK(status IN "
                "('pending','running','completed','interrupted','budget_exhausted','failed'))"
            ),
            "started_at": "TEXT NOT NULL",
            "finished_at": "TEXT",
            "elapsed_seconds": "TEXT NOT NULL",
            "cpu_seconds": "TEXT NOT NULL",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "task": (
        "tasks",
        {
            "id": "TEXT PRIMARY KEY",
            "run_id": "TEXT NOT NULL REFERENCES runs(id)",
            "task_key": "TEXT NOT NULL",
            "generator": "TEXT NOT NULL",
            "generator_version": "INTEGER NOT NULL",
            "parameters_json": "TEXT NOT NULL",
            "status": "TEXT NOT NULL CHECK(status IN ('pending','running','completed','failed'))",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "task_attempt": (
        "task_attempts",
        {
            "id": "TEXT PRIMARY KEY",
            "task_id": "TEXT NOT NULL REFERENCES tasks(id)",
            "attempt": "INTEGER NOT NULL CHECK(attempt>0)",
            "status": (
                "TEXT NOT NULL CHECK(status IN ('running','completed','interrupted','failed'))"
            ),
            "cpu_seconds": "TEXT NOT NULL",
            "elapsed_seconds": "TEXT NOT NULL",
            "error_code": "TEXT",
            "error_message": "TEXT",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "formula": (
        "formulas",
        {
            "id": "TEXT PRIMARY KEY",
            "kind": "TEXT NOT NULL",
            "definition_version": "INTEGER NOT NULL CHECK(definition_version=1)",
            "definition_json": "TEXT NOT NULL",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "candidate": (
        "candidates",
        {
            "id": "TEXT PRIMARY KEY",
            "definition_version": "INTEGER NOT NULL CHECK(definition_version=1)",
            "statement_json": "TEXT NOT NULL",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "candidate_formula": (
        "candidate_formulas",
        {
            "candidate_id": "TEXT NOT NULL REFERENCES candidates(id)",
            "formula_id": "TEXT NOT NULL REFERENCES formulas(id)",
        },
        ("candidate_id", "formula_id"),
    ),
    "origin": (
        "origins",
        {
            "id": "TEXT PRIMARY KEY",
            "candidate_id": "TEXT NOT NULL REFERENCES candidates(id)",
            "run_id": "TEXT NOT NULL REFERENCES runs(id)",
            "task_id": "TEXT REFERENCES tasks(id)",
            "origin_key": "TEXT NOT NULL",
            "source_id": "TEXT REFERENCES sources(id)",
            "input_json": "TEXT NOT NULL",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "numeric_check": (
        "numeric_checks",
        {
            "id": "TEXT PRIMARY KEY",
            "candidate_id": "TEXT NOT NULL REFERENCES candidates(id)",
            "run_id": "TEXT NOT NULL REFERENCES runs(id)",
            "rule": "TEXT NOT NULL",
            "rule_version": "INTEGER NOT NULL",
            "policy_json": "TEXT NOT NULL",
            "status": "TEXT NOT NULL CHECK(status IN ('passed','failed','inconclusive'))",
            "reason_code": "TEXT",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "numeric_measurement": (
        "numeric_measurements",
        {
            "check_id": "TEXT NOT NULL REFERENCES numeric_checks(id)",
            "ordinal": "INTEGER NOT NULL CHECK(ordinal>=0)",
            "requested_dps": "INTEGER NOT NULL CHECK(requested_dps>0)",
            "working_dps": "INTEGER NOT NULL CHECK(working_dps>=requested_dps)",
            "residual": "TEXT",
            "residual_digits": "TEXT",
            "digits_kind": "TEXT CHECK(digits_kind IN ('measured','lower_bound'))",
            "status": "TEXT NOT NULL CHECK(status IN ('passed','failed','inconclusive'))",
            "reason_code": "TEXT",
        },
        ("check_id", "ordinal"),
    ),
    "evaluation": (
        "evaluations",
        {
            "check_id": "TEXT NOT NULL REFERENCES numeric_checks(id)",
            "ordinal": "INTEGER NOT NULL",
            "formula_id": "TEXT NOT NULL REFERENCES formulas(id)",
            "value_text": "TEXT",
            "working_dps": "INTEGER NOT NULL",
            "depth": "INTEGER",
            "diagnostics_json": "TEXT NOT NULL",
            "status": "TEXT NOT NULL",
        },
        ("check_id", "ordinal", "formula_id"),
    ),
    "evidence": (
        "evidence",
        {
            "id": "TEXT PRIMARY KEY",
            "candidate_id": "TEXT NOT NULL REFERENCES candidates(id)",
            "kind": (
                "TEXT NOT NULL CHECK(kind IN ('numeric','known_match','proof','literature_review'))"
            ),
            "numeric_check_id": "TEXT REFERENCES numeric_checks(id)",
            "source_id": "TEXT REFERENCES sources(id)",
            "details_json": "TEXT NOT NULL",
            "artifact_id": "TEXT REFERENCES artifacts(id)",
            "replay_status": "TEXT NOT NULL",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "evidence_event": (
        "evidence_events",
        {
            "id": "TEXT PRIMARY KEY",
            "candidate_id": "TEXT NOT NULL REFERENCES candidates(id)",
            "level": "TEXT NOT NULL CHECK(level IN ('numeric','known','proved','checked'))",
            "evidence_id": "TEXT NOT NULL REFERENCES evidence(id)",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
    "relation": (
        "relations",
        {
            "candidate_id": "TEXT PRIMARY KEY REFERENCES candidates(id)",
            "level": "TEXT NOT NULL CHECK(level IN ('numeric','known','proved','checked'))",
            "evidence_event_id": "TEXT NOT NULL REFERENCES evidence_events(id)",
            "updated_at": "TEXT NOT NULL",
        },
        ("candidate_id",),
    ),
    "transformation": (
        "transformations",
        {
            "id": "TEXT PRIMARY KEY",
            "input_formula_id": "TEXT NOT NULL REFERENCES formulas(id)",
            "output_formula_id": "TEXT NOT NULL REFERENCES formulas(id)",
            "method": "TEXT NOT NULL",
            "method_version": "INTEGER NOT NULL",
            "parameters_json": "TEXT NOT NULL",
            "conditions_json": "TEXT NOT NULL",
            "certificate_artifact_id": "TEXT REFERENCES artifacts(id)",
            "replay_status": "TEXT NOT NULL",
            "created_at": "TEXT NOT NULL",
        },
        ("id",),
    ),
}


class Store:
    """Store records behind one domain validation function."""

    def __init__(
        self,
        path: str | Path,
        validate: Callable[[str, dict[str, Any]], None],
        *,
        readonly: bool = False,
    ) -> None:
        self.path = Path(path)
        if readonly:
            self.db = sqlite3.connect(
                f"file:{self.path.resolve()}?mode=ro", uri=True, isolation_level=None
            )
        else:
            self.path.parent.mkdir(parents=True, exist_ok=True)
            self.db = sqlite3.connect(self.path, isolation_level=None)
        self.db.row_factory = sqlite3.Row
        self.db.execute("PRAGMA foreign_keys=ON")
        version = self.db.execute("PRAGMA user_version").fetchone()[0]
        populated = self.db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()
        if version != 1 and (readonly or version != 0 or populated):
            self.db.close()
            raise ValueError("unsupported database version; use a new database")
        if version == 0:
            with self.transaction():
                for table, columns, keys in TABLES.values():
                    parts = [f'"{k}" {v}' for k, v in columns.items()]
                    if len(keys) > 1:
                        parts.append("PRIMARY KEY (" + ",".join(keys) + ")")
                    self.db.execute(f'CREATE TABLE "{table}" ({",".join(parts)})')
                self.db.execute("CREATE UNIQUE INDEX task_key ON tasks(run_id,task_key)")
                self.db.execute("CREATE UNIQUE INDEX attempt_key ON task_attempts(task_id,attempt)")
                self.db.execute(
                    "CREATE UNIQUE INDEX origin_key ON origins(candidate_id,origin_key)"
                )
                self.db.execute("PRAGMA user_version=1")
        self.validate = validate

    def close(self) -> None:
        self.db.close()

    def __enter__(self) -> Store:
        return self

    def __exit__(self, *args: Any) -> None:
        self.close()

    @contextlib.contextmanager
    def transaction(self) -> Iterator[None]:
        """Commit a unit of work, including nested service calls."""
        name = "s" + uid().replace("-", "")
        self.db.execute(f"SAVEPOINT {name}")
        try:
            yield
            self.db.execute(f"RELEASE {name}")
        except BaseException:
            self.db.execute(f"ROLLBACK TO {name}")
            self.db.execute(f"RELEASE {name}")
            raise

    def records(self, kind: str, /, **where: Any) -> list[dict[str, Any]]:
        """Read records in an explicit stable order."""
        table, columns, keys = TABLES[kind]
        if set(where) - columns.keys():
            raise ValueError("unknown query field")
        query = f'SELECT * FROM "{table}"'
        if where:
            query += " WHERE " + " AND ".join(f'"{k}" IS ?' for k in where)
        order = (["created_at"] if "created_at" in columns else []) + list(keys)
        query += " ORDER BY " + ",".join(order)
        rows = self.db.execute(query, tuple(where.values())).fetchall()
        return [
            {k: json.loads(v) if k.endswith("_json") else v for k, v in dict(r).items()}
            for r in rows
        ]

    def get(self, kind: str, /, **where: Any) -> dict[str, Any]:
        rows = self.records(kind, **where)
        if len(rows) != 1:
            raise ValueError(f"expected one {kind}, found {len(rows)}")
        return rows[0]

    def put(self, kind: str, data: dict[str, Any]) -> None:
        """Insert an immutable record, or accept an identical existing record."""
        table, columns, keys = TABLES[kind]
        if set(data) != set(columns):
            raise ValueError(f"{kind}: fields differ: {set(data) ^ set(columns)}")
        self.validate(kind, data)
        old = self.records(kind, **{k: data[k] for k in keys})
        if old:
            ignored = {"created_at"} if kind in {"formula", "candidate", "artifact"} else set()
            if {k: v for k, v in old[0].items() if k not in ignored} != {
                k: v for k, v in data.items() if k not in ignored
            }:
                raise ValueError(f"conflicting {kind} record")
            return
        fields = ",".join(f'"{k}"' for k in data)
        values = [canonical_json(v) if k.endswith("_json") else v for k, v in data.items()]
        self.db.execute(
            f'INSERT INTO "{table}" ({fields}) VALUES ({",".join("?" for _ in data)})', values
        )

    def update(self, kind: str, key: str, **changes: Any) -> None:
        """Update execution state. Mathematical records stay immutable."""
        mutable = {
            "run": {"status", "finished_at", "elapsed_seconds", "cpu_seconds"},
            "task": {"status"},
            "task_attempt": {
                "status",
                "elapsed_seconds",
                "cpu_seconds",
                "error_code",
                "error_message",
            },
            "relation": {"level", "evidence_event_id", "updated_at"},
        }
        if kind not in mutable or set(changes) - mutable[kind]:
            raise ValueError("record fields are immutable")
        table, columns, keys = TABLES[kind]
        if len(keys) != 1 or set(changes) - columns.keys():
            raise ValueError("invalid update")
        data = self.get(kind, **{keys[0]: key})
        data.update(changes)
        self.validate(kind, data)
        values = [canonical_json(v) if k.endswith("_json") else v for k, v in changes.items()]
        self.db.execute(
            f'UPDATE "{table}" SET '
            + ",".join(f'"{k}"=?' for k in changes)
            + f' WHERE "{keys[0]}"=?',
            [*values, key],
        )
