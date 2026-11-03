"""Small experiments exercise workers, recovery, exchange and reports."""

from __future__ import annotations

from decimal import Decimal
from pathlib import Path
from typing import Any

import pytest

from genesis import dashboard
from genesis.core.records import now
from genesis.core.report import markdown, query_run
from genesis.domains.constants.config import Box, ExperimentConfig, Family, Relations, load_config
from genesis.domains.constants.experiment import new_run, replay, run_experiment
from genesis.domains.constants.generators import execute_task, generate_tasks
from genesis.domains.constants.repository import Repository

ROOT = Path(__file__).resolve().parents[1]


def config(workers: int = 1) -> ExperimentConfig:
    return ExperimentConfig(
        name="small",
        generator=Relations(basis=["atan(1/2)", "atan(1/3)", "pi"]),
        workers=workers,
        budget_cpu_hours=Decimal("0.02"),
    )


def test_end_to_end_and_completed_resume(tmp_path: Path) -> None:
    path = tmp_path / "work" / "discovery.sqlite"
    with Repository(path) as repo:
        run_id = run_experiment(repo, config(), ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        assert len(repo.store.records("candidate")) == 1
        assert len(repo.store.records("relation")) == 1
        assert len(repo.store.records("numeric_check")) == 1
        run_experiment(repo, None, ROOT, resume=run_id)
        assert len(repo.store.records("numeric_check")) == 1
        candidate_id = repo.store.records("candidate")[0]["id"]
        _, check_id = replay(repo, candidate_id, ROOT)
        assert repo.store.get("numeric_check", id=check_id)["status"] == "passed"
        assert len(repo.store.records("numeric_check")) == 2
        output = tmp_path / "exchange" / "data.jsonl"
        repo.export(output, "jsonl")
        report = query_run(repo.store, run_id)
        assert report["summary"]["checks"] == {"passed": 1}
        assert "measured" in markdown(report)
        assert float(repo.store.get("run", id=run_id)["cpu_seconds"]) > 0
    with Repository(tmp_path / "other" / "discovery.sqlite") as other:
        other.import_file(output)
        assert len(other.store.records("candidate")) == 1
        assert query_run(other.store, run_id)["summary"]["checks"] == {"passed": 1}
    assert dashboard.collect(path)["relations"][0]["level"] == "numeric"


def test_single_and_multiple_workers(tmp_path: Path) -> None:
    ids = []
    for workers in (1, 2):
        with Repository(tmp_path / str(workers) / "discovery.sqlite") as repo:
            run_experiment(repo, config(workers), ROOT)
            ids.append([c["id"] for c in repo.store.records("candidate")])
    assert ids[0] == ids[1]
    assert len(ids[0]) == 1


def test_interruption_and_resume(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from genesis.core.run import dispatch as real
    from genesis.domains.constants import experiment

    def interrupt(
        jobs: Any,
        execute: Any,
        context: Any,
        workers: Any,
        seconds: Any,
        start: Any,
        complete: Any,
        heartbeat: Any,
        fail: Any,
    ) -> None:
        job = next(iter(jobs))
        start(job)
        raise KeyboardInterrupt

    with Repository(tmp_path / "discovery.sqlite") as repo:
        monkeypatch.setattr(experiment, "dispatch", interrupt)
        run_id = run_experiment(repo, config(), ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "interrupted"
        assert repo.store.records("task_attempt")[0]["status"] == "interrupted"
        monkeypatch.setattr(experiment, "dispatch", real)
        run_experiment(repo, None, ROOT, resume=run_id)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        assert len(repo.store.records("candidate")) == 1
        assert len(repo.store.records("numeric_check")) == 1
        attempts = repo.store.records("task_attempt")
        assert any(a["attempt"] == 2 and a["status"] == "completed" for a in attempts)


def test_budget_is_cumulative(tmp_path: Path) -> None:
    cfg = config().model_copy(update={"budget_cpu_hours": Decimal("0.00000001")})
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = run_experiment(repo, cfg, ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "budget_exhausted"
        elapsed = repo.store.get("run", id=run_id)["elapsed_seconds"]
        run_experiment(repo, None, ROOT, resume=run_id)
        assert repo.store.get("run", id=run_id)["elapsed_seconds"] == elapsed


def test_resume_rejects_changed_code(tmp_path: Path) -> None:
    root = tmp_path / "source"
    (root / "src").mkdir(parents=True)
    (root / "src" / "code.py").write_text("x = 1\n")
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = new_run(repo, config().model_dump(mode="json"), root)
        (root / "src" / "code.py").write_text("x = 2\n")
        with pytest.raises(ValueError, match="same code"):
            run_experiment(repo, None, root, resume=run_id)
        assert repo.store.get("run", id=run_id)["status"] == "pending"


def test_resume_allows_unrelated_config_and_keeps_archive(tmp_path: Path) -> None:
    import io
    import zipfile

    root = tmp_path / "source"
    (root / "configs").mkdir(parents=True)
    (root / "configs" / "original.yaml").write_text("name: original\n")
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = new_run(repo, config().model_dump(mode="json"), root)
        initial = repo.store.get("run", id=run_id)
        artifact = repo.store.get("artifact", id=initial["code_artifact_id"])
        content = (repo.store.path.parent / artifact["relative_path"]).read_bytes()
        with zipfile.ZipFile(io.BytesIO(content)) as archive:
            assert "configs/original.yaml" in archive.namelist()
        (root / "configs" / "unrelated.yaml").write_text("name: unrelated\n")
        run_experiment(repo, None, root, resume=run_id)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        assert repo.store.get("run", id=run_id)["code_artifact_id"] == initial["code_artifact_id"]


def test_resume_rejects_changed_selected_configuration(tmp_path: Path) -> None:
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = new_run(repo, config().model_dump(mode="json"), ROOT)
        changed = config().model_copy(update={"maxcoeff": 1234})
        with pytest.raises(ValueError, match="same experiment configuration"):
            run_experiment(repo, changed, ROOT, resume=run_id)
        assert repo.store.get("run", id=run_id)["status"] == "pending"


@pytest.mark.parametrize("filename", ["uv.lock", "pyproject.toml", ".python-version"])
def test_resume_rejects_changed_build_files(tmp_path: Path, filename: str) -> None:
    root = tmp_path / "source"
    root.mkdir()
    (root / filename).write_text("original\n")
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = new_run(repo, config().model_dump(mode="json"), root)
        (root / filename).write_text("changed\n")
        with pytest.raises(ValueError, match="same code"):
            run_experiment(repo, None, root, resume=run_id)


def test_resume_rejects_changed_check_rule(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    from genesis.domains.constants import experiment

    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = new_run(repo, config().model_dump(mode="json"), ROOT)
        monkeypatch.setattr(experiment, "CHECK_RULE_VERSION", 999)
        with pytest.raises(ValueError, match="same code"):
            run_experiment(repo, None, ROOT, resume=run_id)


def test_small_pcf_flow(tmp_path: Path) -> None:
    cfg = ExperimentConfig(
        name="golden",
        generator=Box(deg_a=0, deg_b=0, range_a=1, range_b=1),
        targets=["phi"],
        workers=2,
    )
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = run_experiment(repo, cfg, ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        assert len(repo.store.records("relation")) >= 1
        assert all(c["status"] == "passed" for c in repo.store.records("numeric_check"))


def test_generator_recovers_apery_shape() -> None:
    cfg = ExperimentConfig(
        name="apery",
        generator=Family(kind="apery", k=3, cmax=1, amax=17, low_range=5),
        targets=["zeta(3)"],
    )
    task = next(t for t in generate_tasks(cfg) if t["b"] == [5, 27, 51, 34])
    result = execute_task(task, cfg)
    assert result["candidates"]


def test_config_rejects_unknown_and_duplicate_fields(tmp_path: Path) -> None:
    path = tmp_path / "bad.yaml"
    for text in (
        "name: a\nname: b\n",
        "name: a\nunknown: 1\ngenerator:\n  kind: relations\n  basis: [pi, e]\n",
    ):
        path.write_text(text)
        with pytest.raises(ValueError):
            load_config(path)


def test_partial_search_result_is_recovered(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from genesis.core.run import dispatch as real
    from genesis.domains.constants import experiment

    def interrupt_after_save(
        jobs: Any,
        execute: Any,
        context: Any,
        workers: Any,
        seconds: Any,
        start: Any,
        complete: Any,
        heartbeat: Any,
        fail: Any,
    ) -> None:
        job = next(iter(jobs))
        start(job)
        complete(job, execute(job["parameters_json"], context))
        heartbeat()
        raise KeyboardInterrupt

    with Repository(tmp_path / "discovery.sqlite") as repo:
        monkeypatch.setattr(experiment, "dispatch", interrupt_after_save)
        run_id = run_experiment(repo, config(), ROOT)
        assert len(repo.store.records("candidate")) == 1
        assert repo.store.records("numeric_check") == []
        monkeypatch.setattr(experiment, "dispatch", real)
        run_experiment(repo, None, ROOT, resume=run_id)
        assert len(repo.store.records("origin")) == 1
        assert len(repo.store.records("numeric_check")) == 1
        assert repo.store.get("run", id=run_id)["finished_at"] >= now()[:10]
