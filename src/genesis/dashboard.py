"""Read-only research monitor from stored runs and bounded review notes."""

from __future__ import annotations

import contextlib
import html
import json
import sqlite3
from datetime import UTC, datetime
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any

from genesis.core.report import query_run
from genesis.domains.constants.repository import Repository

REVIEW_FILES = (
    ("pfq_handbook_comparison.json", "Supplied handbook", "pairwise_invariant_comparisons"),
    ("pfq3_2017_table2_review.json", "2017 paper · Table 2", "comparisons"),
    (
        "pfq3_2017_thomae_review.json",
        "2017 paper · parameter transforms",
        "candidate_invariant_comparisons",
    ),
)


def collect(path: Path) -> dict[str, Any]:
    """Read current records without creating or changing a database."""
    if path.is_dir():
        runs, relations = [], []
        for store_path in sorted(path.rglob("discovery.sqlite")):
            data = collect(store_path)
            runs.extend(data["runs"])
            relations.extend(data["relations"])
        return {"runs": runs, "relations": relations}
    if not path.exists():
        return {"runs": [], "relations": []}
    with sqlite3.connect(f"file:{path.resolve()}?mode=ro", uri=True) as db:
        if db.execute("PRAGMA user_version").fetchone()[0] != 1:
            raise ValueError("unsupported database version")
    with Repository(path, readonly=True) as repo:
        return {
            "runs": [query_run(repo.store, run["id"]) for run in repo.store.records("run")],
            "relations": repo.store.records("relation"),
        }


def _read_note(path: Path) -> dict[str, Any] | None:
    try:
        value = json.loads(path.read_text())
        return value if isinstance(value, dict) else None
    except (OSError, ValueError):
        return None


def _polynomial(coefficients: list[str]) -> str:
    terms = []
    for power in reversed(range(len(coefficients))):
        coefficient = int(coefficients[power])
        if not coefficient:
            continue
        variable = "" if power == 0 else "n" if power == 1 else f"n^{power}"
        magnitude = str(abs(coefficient)) if power == 0 or abs(coefficient) != 1 else ""
        term = magnitude + ("·" if magnitude and variable else "") + variable
        terms.append(("-" if coefficient < 0 else "+", term))
    if not terms:
        return "0"
    return (
        ("-" if terms[0][0] == "-" else "")
        + terms[0][1]
        + "".join(f" {sign} {term}" for sign, term in terms[1:])
    )


def _statement(item: dict[str, Any]) -> tuple[str, list[str]]:
    definitions = {f["id"]: f["definition_json"] for f in item["formulas"]}
    notes: list[str] = []
    names: dict[str, str] = {}
    for identifier, definition in definitions.items():
        if definition["kind"] == "expression":
            names[identifier] = definition["text"].replace("catalan", "G")
        elif definition["kind"] == "pcf":
            name = "x" if "x" not in names.values() else f"x{len(notes) + 1}"
            names[identifier] = name
            b0 = definition["b0"]
            start = str(b0["numerator"])
            if b0["denominator"] != "1":
                start += "/" + str(b0["denominator"])
            notes.extend(
                [
                    f"{name} = {start} + a(1)/(b(1) + a(2)/(b(2) + …))",
                    "a(n) = " + _polynomial(definition["a"]),
                    "b(n) = " + _polynomial(definition["b"]),
                ]
            )
        else:
            names[identifier] = definition["kind"]

    def term(node: dict[str, Any]) -> str:
        if node["op"] == "formula":
            return names[node["id"]]
        if node["op"] == "integer":
            return str(node["value"])
        if node["op"] == "product":
            return "·".join(term(child) for child in node["args"])
        return json.dumps(node, ensure_ascii=False)

    statement = item["candidate"]["statement_json"]
    parts = []
    for coefficient, basis in zip(statement["coefficients"], statement["basis"], strict=True):
        number = int(coefficient)
        if number == 0:
            continue
        value = term(basis)
        magnitude = str(abs(number)) if value == "1" or abs(number) != 1 else ""
        if value != "1":
            magnitude += ("·" if magnitude else "") + value
        parts.append(("-" if number < 0 else "+", magnitude))
    equation = "-" if parts and parts[0][0] == "-" else ""
    if parts:
        equation += parts[0][1] + "".join(f" {sign} {value}" for sign, value in parts[1:])
    return equation + " = 0", notes


def monitor(path: Path) -> dict[str, Any]:
    """Build a display model; review notes never change evidence levels."""
    data = collect(path)
    candidates: dict[str, Any] = {}
    runs = []
    for report in data["runs"]:
        run = report["run"]
        name = run["config_json"].get("name", run["id"])
        campaign = "catalan" if name.startswith("pfq3_catalan_") else "other"
        tasks = report["summary"]["tasks"]
        total = sum(tasks.values())
        done = sum(tasks.get(state, 0) for state in ("completed", "failed", "skipped"))
        runs.append(
            {
                "id": run["id"],
                "name": name,
                "campaign": campaign,
                "status": run["status"],
                "tasks": tasks,
                "total": total,
                "done": done,
                "candidates": report["summary"]["candidates"],
                "cpu": run["cpu_seconds"],
                "elapsed": run["elapsed_seconds"],
                "started": run["started_at"],
                "finished": run["finished_at"],
            }
        )
        for item in report["results"]:
            identifier = item["candidate"]["id"]
            if identifier not in candidates:
                equation, formulas = _statement(item)
                candidates[identifier] = {
                    "id": identifier,
                    "equation": equation,
                    "formulas": formulas,
                    "runs": [],
                    "levels": [],
                    "measurements": [],
                    "directions": [],
                    "reviews": [],
                }
            entry = candidates[identifier]
            entry["runs"].append(run["id"])
            level = item["relation"]["level"] if item["relation"] else "unverified"
            if level not in entry["levels"]:
                entry["levels"].append(level)
            for check in item["checks"]:
                for measurement in check["measurements"]:
                    if measurement["residual_digits"] is not None:
                        entry["measurements"].append(
                            {
                                "requested": measurement["requested_dps"],
                                "digits": measurement["residual_digits"],
                                "status": measurement["status"],
                                "rule": check["rule_version"],
                            }
                        )
            for origin in item["origins"]:
                direction = origin["input_json"].get("direction")
                if direction and direction not in entry["directions"]:
                    entry["directions"].append(direction)
            for evidence in item["evidence"]:
                if evidence["kind"] == "literature_review":
                    label = evidence["details_json"].get("review", "Source review attached")
                    if label not in entry["reviews"]:
                        entry["reviews"].append(label)
    reviews = []
    if path.is_dir():
        for filename, title, count_key in REVIEW_FILES:
            note = _read_note(path / filename)
            if note is not None:
                count = note.get(count_key)
                reviews.append(
                    {
                        "title": title,
                        "comparisons": count,
                        "matches": len(note.get("matches", [])),
                        "scope": note.get(
                            "scope", note.get("scope_limit", "Bounded comparison only.")
                        ),
                        "updated": datetime.fromtimestamp(
                            (path / filename).stat().st_mtime, UTC
                        ).isoformat(),
                    }
                )
    access = _read_note(path / "pfq3_DS00_access.json") if path.is_dir() else None
    return {
        "runs": runs,
        "candidates": list(candidates.values()),
        "reviews": reviews,
        "source_needed": access,
        "updated": datetime.now(UTC).isoformat(),
        "default_scope": "catalan" if any(r["campaign"] == "catalan" for r in runs) else "all",
    }


def render(path: Path, *, refresh: bool = False) -> str:
    data = monitor(path)
    blob = (
        json.dumps(data, ensure_ascii=False, allow_nan=False)
        .replace("<", "\\u003c")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )
    template = Path(__file__).with_name("dashboard.html").read_text()
    # Keep a useful, escaped run list when scripting is disabled.
    fallback = "".join(
        f"<li>{html.escape(run['name'])} · {html.escape(run['status'])}</li>"
        for run in data["runs"]
    )
    if not fallback:
        fallback = "<li>No runs found in the selected store or results directory.</li>"
    return (
        template.replace("__DATA__", blob)
        .replace("__FALLBACK__", fallback)
        .replace("__REFRESH__", "true" if refresh else "false")
    )


def serve(path: Path, host: str = "127.0.0.1", port: int = 8765) -> None:
    """Serve fresh records on each request; poll without resetting the view."""

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self) -> None:
            route = self.path.split("?")[0]
            if route not in {"/", "/index.html", "/api/state"}:
                self.send_error(404)
                return
            try:
                body = (
                    json.dumps(monitor(path), allow_nan=False).encode()
                    if route == "/api/state"
                    else render(path, refresh=True).encode()
                )
            except (OSError, ValueError, sqlite3.Error) as error:
                self.send_error(503, str(error))
                return
            self.send_response(200)
            self.send_header(
                "Content-Type",
                "application/json" if route == "/api/state" else "text/html; charset=utf-8",
            )
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

    with ThreadingHTTPServer((host, port), Handler) as server:
        print(f"dashboard: http://{host}:{port}/", flush=True)
        with contextlib.suppress(KeyboardInterrupt):
            server.serve_forever()
