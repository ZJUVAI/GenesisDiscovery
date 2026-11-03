"""CMF controls use the same saved checks as other constants experiments."""

import json
from decimal import Decimal
from pathlib import Path

from genesis.domains.constants.config import CMF, ExperimentConfig
from genesis.domains.constants.experiment import run_experiment
from genesis.domains.constants.repository import Repository

ROOT = Path(__file__).resolve().parents[1]


def test_cmf_control_rechecks_and_saves_audit(tmp_path: Path) -> None:
    cfg = ExperimentConfig(
        name="cmf-control",
        generator=CMF(control=True),
        targets=["zeta(3)"],
        workers=1,
        budget_cpu_hours=Decimal("0.02"),
        maxcoeff=1000000,
    )
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = run_experiment(repo, cfg, ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        assert len(repo.store.records("numeric_check", run_id=run_id)) == 1
        assert repo.store.records("numeric_check", run_id=run_id)[0]["status"] == "passed"
        audits = []
        for artifact in repo.store.records("artifact"):
            if artifact["media_type"] == "application/json":
                audits.append(json.loads((tmp_path / artifact["relative_path"]).read_text()))
        assert len(audits) == 1
        assert audits[0]["run_id"] == run_id
        assert audits[0]["candidate_count"] == 1
        run_experiment(repo, None, ROOT, resume=run_id)
        assert len(repo.store.records("numeric_check", run_id=run_id)) == 1


def test_empty_cmf_search_retains_sample_audit(tmp_path: Path) -> None:
    cfg = ExperimentConfig(
        name="cmf-sample",
        generator=CMF(sample_size=1),
        targets=["zeta(3)"],
        workers=1,
        budget_cpu_hours=Decimal("0.02"),
    )
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = run_experiment(repo, cfg, ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        artifacts = [
            a for a in repo.store.records("artifact") if a["media_type"] == "application/json"
        ]
        audit = json.loads((tmp_path / artifacts[0]["relative_path"]).read_text())
        assert audit["counts"]["sampled"] == 1


def test_constraint_blocks_save_complete_grid_coverage(tmp_path: Path) -> None:
    cfg = ExperimentConfig(
        name="cmf-constraints",
        generator=CMF(mode="constraints", degree=3, coeff_range=1, prefix_length=1),
        targets=["zeta(3)"],
        workers=1,
        budget_cpu_hours=Decimal("0.02"),
    )
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = run_experiment(repo, cfg, ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        tasks = repo.store.records("task", run_id=run_id)
        assert len(tasks) == 3
        assert all(task["status"] == "completed" for task in tasks)
        audits = [
            json.loads((tmp_path / artifact["relative_path"]).read_text())
            for artifact in repo.store.records("artifact")
            if artifact["media_type"] == "application/json"
        ]
        assert len(audits) == 3
        assert all(audit["counts"]["complete"] for audit in audits)
        assert sum(audit["counts"]["covered_assignments"] for audit in audits) == 3**14
        assert sum(audit["counts"]["accepted"] for audit in audits) == 0
