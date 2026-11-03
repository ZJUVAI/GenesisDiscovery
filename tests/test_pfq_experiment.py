"""The published Catalan path must pass the shared numeric pipeline."""

import json
from pathlib import Path

from genesis.domains.constants.config import load_config
from genesis.domains.constants.experiment import run_experiment
from genesis.domains.constants.repository import Repository

ROOT = Path(__file__).resolve().parents[1]


def test_pfq_catalan_control_saves_numeric_evidence_and_scale(tmp_path: Path) -> None:
    config = load_config(ROOT / "configs/pfq3_catalan_control.yaml")
    with Repository(tmp_path / "discovery.sqlite") as repo:
        run_id = run_experiment(repo, config, ROOT)
        assert repo.store.get("run", id=run_id)["status"] == "completed"
        checks = repo.store.records("numeric_check", run_id=run_id)
        assert len(checks) == 1
        assert checks[0]["status"] == "passed"
        assert repo.store.records("relation")[0]["level"] == "numeric"
        audits = [
            json.loads((tmp_path / item["relative_path"]).read_text())
            for item in repo.store.records("artifact")
            if item["media_type"] == "application/json"
        ]
        assert len(audits) == 1
        assert audits[0]["trajectory"]["content_divisor"] == 262144
        assert audits[0]["trajectory"]["value_map_certified"] is False
