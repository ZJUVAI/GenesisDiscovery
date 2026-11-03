"""Run manifests, task checkpoints and resumable constant experiments."""

from __future__ import annotations

import hashlib
import io
import multiprocessing
import os
import resource
import time
import zipfile
from collections.abc import Iterator
from pathlib import Path
from typing import Any

from genesis.core.records import canonical_json, digest, now, uid
from genesis.core.run import BudgetReached, dispatch
from genesis.core.verify import CHECK_RULE_VERSION
from genesis.domains.constants.config import ExperimentConfig, Relations
from genesis.domains.constants.generators import execute_task, generate_tasks, task_key
from genesis.domains.constants.models import formula_ids
from genesis.domains.constants.pipeline import verify_candidate
from genesis.domains.constants.repository import Repository


def code_snapshot(root: Path) -> tuple[bytes, str]:
    """Capture source and tools, including files that are not committed."""
    files = [
        p
        for folder in ("src", "configs")
        for p in (root / folder).rglob("*")
        if p.is_file() and "__pycache__" not in p.parts
    ]
    files += [
        root / name
        for name in ("pyproject.toml", "uv.lock", ".python-version")
        if (root / name).exists()
    ]
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", zipfile.ZIP_DEFLATED) as archive:
        for path in sorted(files):
            info = zipfile.ZipInfo(str(path.relative_to(root)), (1980, 1, 1, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            archive.writestr(info, path.read_bytes())
    lock = root / "uv.lock"
    return output.getvalue(), "sha256:" + hashlib.sha256(
        lock.read_bytes() if lock.exists() else b""
    ).hexdigest()


def _environment() -> dict[str, str]:
    import platform
    from importlib.metadata import version

    return {
        "python": platform.python_version(),
        **{
            name: version(name)
            for name in ("genesis-discovery", "mpmath", "sympy", "numpy", "pydantic", "pyyaml")
        },
    }


def source_identity(snapshot: bytes) -> str:
    """Hash source and build files. Archived experiment files do not affect resume."""
    with zipfile.ZipFile(io.BytesIO(snapshot)) as archive:
        return digest(
            {
                name: hashlib.sha256(archive.read(name)).hexdigest()
                for name in sorted(archive.namelist())
                if name.startswith("src/")
                or name in {"pyproject.toml", "uv.lock", ".python-version"}
            }
        )


def new_run(repo: Repository, config: dict[str, Any], root: Path) -> str:
    snapshot, lock = code_snapshot(root)
    artifact_id = repo.artifact(snapshot, "application/zip")
    run_id = uid()
    frozen = {
        **config,
        "environment": _environment(),
        "check_rule_version": CHECK_RULE_VERSION,
        "resume_identity": {"version": 1, "source_hash": source_identity(snapshot)},
    }
    repo.store.put(
        "run",
        {
            "id": run_id,
            "config_json": frozen,
            "config_hash": digest(frozen),
            "code_artifact_id": artifact_id,
            "lock_hash": lock,
            "status": "pending",
            "started_at": now(),
            "finished_at": None,
            "cpu_seconds": "0",
            "elapsed_seconds": "0",
            "created_at": now(),
        },
    )
    return run_id


def _check_payload(repo: Repository, candidate_id: str) -> dict[str, Any]:
    candidate = repo.store.get("candidate", id=candidate_id)
    return {
        "kind": "verify",
        "candidate": candidate,
        "formulas": {
            fid: repo.store.get("formula", id=fid)
            for fid in formula_ids(candidate["statement_json"])
        },
    }


def execute(parameters: dict[str, Any], config: ExperimentConfig) -> dict[str, Any]:
    """Worker entry point for discovery or replay."""
    if parameters["kind"] != "verify":
        return execute_task(parameters, config)
    started = time.process_time()
    result = verify_candidate(parameters["candidate"], parameters["formulas"], config.check)
    return {
        "check": result,
        "candidate_id": parameters["candidate"]["id"],
        "cpu_seconds": str(time.process_time() - started),
    }


def _task(repo: Repository, run_id: str, parameters: dict[str, Any]) -> dict[str, Any]:
    # Verify task identities exclude event times in loaded records.
    identity = (
        {"kind": "verify", "candidate_id": parameters["candidate"]["id"]}
        if parameters["kind"] == "verify"
        else parameters
    )
    key = task_key(identity)
    existing = repo.store.records("task", run_id=run_id, task_key=key)
    if existing:
        return existing[0]
    task = {
        "id": uid(),
        "run_id": run_id,
        "task_key": key,
        "generator": parameters["kind"],
        "generator_version": 1,
        "parameters_json": parameters,
        "status": "pending",
        "created_at": now(),
    }
    repo.store.put("task", task)
    return task


def run_experiment(
    repo: Repository, config: ExperimentConfig | None, root: Path, resume: str | None = None
) -> str:
    """Execute one bounded run or resume its unfinished tasks."""
    purpose = "search"
    if resume is None:
        if config is None:
            raise ValueError("a new run requires a configuration")
        run_id = new_run(repo, config.model_dump(mode="json"), root)
    else:
        run_id = resume
        previous = repo.store.get("run", id=run_id)
        frozen = dict(previous["config_json"])
        environment = frozen.pop("environment")
        rule_version = frozen.pop("check_rule_version")
        identity = frozen.pop("resume_identity", None)
        purpose = frozen.pop("purpose", "search")
        saved_config = ExperimentConfig.model_validate(frozen)
        if config is not None and config != saved_config:
            raise ValueError("resume requires the same experiment configuration")
        config = saved_config
        snapshot, lock = code_snapshot(root)
        code_matches = (
            identity == {"version": 1, "source_hash": source_identity(snapshot)}
            if identity is not None
            else "sha256:" + hashlib.sha256(snapshot).hexdigest() == previous["code_artifact_id"]
        )
        if (
            environment != _environment()
            or rule_version != CHECK_RULE_VERSION
            or lock != previous["lock_hash"]
            or not code_matches
        ):
            raise ValueError("resume requires the same code, dependencies and check rule")
    assert config is not None
    initial = repo.store.get("run", id=run_id)
    elapsed_before = float(initial["elapsed_seconds"])
    cpu_before = float(initial["cpu_seconds"])
    limit = float(config.budget_cpu_hours) * 3600 / config.workers
    remaining = limit - elapsed_before
    if remaining <= 0:
        repo.store.update("run", run_id, status="budget_exhausted", finished_at=now())
        return run_id
    # Recover attempts left active by a terminated parent.
    for task in repo.store.records("task", run_id=run_id):
        for attempt in repo.store.records("task_attempt", task_id=task["id"], status="running"):
            repo.store.update(
                "task_attempt", attempt["id"], status="interrupted", error_code="parent_stopped"
            )
        if task["status"] == "running":
            repo.store.update("task", task["id"], status="pending")
    start_wall, start_cpu = time.monotonic(), time.process_time()
    children_before = resource.getrusage(resource.RUSAGE_CHILDREN)
    reaped_before = children_before.ru_utime + children_before.ru_stime
    recorded_cpu = cpu_before
    active: dict[str, tuple[str, float]] = {}
    repo.store.update("run", run_id, status="running", finished_at=None)

    def heartbeat() -> None:
        nonlocal recorded_cpu
        reaped = resource.getrusage(resource.RUSAGE_CHILDREN)
        children_cpu = reaped.ru_utime + reaped.ru_stime - reaped_before
        ticks = os.sysconf("SC_CLK_TCK")
        for child in multiprocessing.active_children():
            try:
                # Parentheses may occur in the process name; split after the final one.
                fields = Path(f"/proc/{child.pid}/stat").read_text().rsplit(")", 1)[1].split()
                children_cpu += (int(fields[11]) + int(fields[12])) / ticks
            except (OSError, IndexError, ValueError):
                continue
        recorded_cpu = max(
            recorded_cpu, cpu_before + children_cpu + time.process_time() - start_cpu
        )
        repo.store.update(
            "run",
            run_id,
            elapsed_seconds=str(elapsed_before + time.monotonic() - start_wall),
            cpu_seconds=str(recorded_cpu),
        )

    def jobs() -> Iterator[dict[str, Any]]:
        # Check already saved candidates first, including those from an interrupted search task.
        for task in repo.store.records("task", run_id=run_id):
            if task["generator"] == "verify" and task["status"] != "completed":
                yield task
        for parameters in () if purpose == "verify" else generate_tasks(config):
            task = _task(repo, run_id, parameters)
            if task["status"] != "completed":
                yield task
        # Discovery tasks can create verify tasks while this iterator is being consumed.
        while True:
            pending = [
                t
                for t in repo.store.records("task", run_id=run_id)
                if t["generator"] == "verify" and t["status"] == "pending" and t["id"] not in active
            ]
            if not pending:
                break
            yield from pending

    def started(task: dict[str, Any]) -> None:
        attempts = repo.store.records("task_attempt", task_id=task["id"])
        attempt_id = uid()
        with repo.store.transaction():
            repo.store.put(
                "task_attempt",
                {
                    "id": attempt_id,
                    "task_id": task["id"],
                    "attempt": len(attempts) + 1,
                    "status": "running",
                    "cpu_seconds": "0",
                    "elapsed_seconds": "0",
                    "error_code": None,
                    "error_message": None,
                    "created_at": now(),
                },
            )
            repo.store.update("task", task["id"], status="running")
        active[task["id"]] = attempt_id, time.monotonic()

    def completed(task: dict[str, Any], result: dict[str, Any]) -> None:
        attempt_id, since = active[task["id"]]
        with repo.store.transaction():
            if "check" in result:
                repo.save_check(result["candidate_id"], run_id, config.check, result["check"])
            else:
                if "audit" in result:
                    repo.artifact(
                        canonical_json(
                            {"run_id": run_id, "task_id": task["id"], **result["audit"]}
                        ).encode(),
                        "application/json",
                    )
                for item in result["candidates"]:
                    candidate = item["candidate"]
                    origin = {
                        "id": uid(),
                        "candidate_id": candidate["id"],
                        "run_id": run_id,
                        "task_id": task["id"],
                        "origin_key": f"{run_id}:{task['task_key']}:{candidate['id']}",
                        "source_id": None,
                        "input_json": item["input"],
                        "created_at": now(),
                    }
                    repo.save_candidate(item["formulas"], candidate, origin)
                    _task(repo, run_id, _check_payload(repo, candidate["id"]))
            repo.store.update(
                "task_attempt",
                attempt_id,
                status="completed",
                cpu_seconds=result["cpu_seconds"],
                elapsed_seconds=str(time.monotonic() - since),
            )
            repo.store.update("task", task["id"], status="completed")
        active.pop(task["id"])

    def failed(task: dict[str, Any], error: Exception) -> None:
        attempt_id, since = active.pop(task["id"])
        with repo.store.transaction():
            repo.store.update(
                "task_attempt",
                attempt_id,
                status="failed",
                elapsed_seconds=str(time.monotonic() - since),
                error_code=type(error).__name__,
                error_message=str(error),
            )
            repo.store.update("task", task["id"], status="failed")

    status = "completed"
    try:
        # Discovery may finish after jobs() reaches its end. Drain new check tasks in another pass.
        while True:
            heartbeat()
            seconds = limit - (elapsed_before + time.monotonic() - start_wall)
            dispatch(
                jobs(),
                execute,
                config,
                config.workers,
                seconds,
                started,
                completed,
                heartbeat,
                failed,
            )
            if not repo.store.records("task", run_id=run_id, status="pending"):
                break
    except BudgetReached:
        status = "budget_exhausted"
    except KeyboardInterrupt:
        status = "interrupted"
    except BaseException:
        status = "failed"
        raise
    finally:
        with repo.store.transaction():
            for task_id, (attempt_id, since) in active.items():
                repo.store.update(
                    "task_attempt",
                    attempt_id,
                    status="interrupted",
                    elapsed_seconds=str(time.monotonic() - since),
                    error_code=status,
                )
                repo.store.update("task", task_id, status="pending")
            heartbeat()
            repo.store.update("run", run_id, status=status, finished_at=now())
    return run_id


def replay(repo: Repository, candidate_id: str, root: Path) -> tuple[str, str]:
    """Create an independent bounded run for a fresh candidate check."""
    config = ExperimentConfig(name="verify", generator=Relations(basis=["pi", "pi^2"]), workers=1)
    run_id = new_run(repo, {**config.model_dump(mode="json"), "purpose": "verify"}, root)
    _task(repo, run_id, _check_payload(repo, candidate_id))
    # Resume only the check: no new search tasks are generated for a replay run.
    result_id = run_experiment(repo, None, root, resume=run_id)
    checks = repo.store.records("numeric_check", run_id=result_id)
    return result_id, checks[0]["id"] if checks else ""
