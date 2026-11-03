from pathlib import Path

from genesis import dashboard
from genesis.cli import main
from genesis.domains.constants.config import ExperimentConfig, Relations
from genesis.domains.constants.experiment import new_run
from genesis.domains.constants.repository import Repository

ROOT = Path(__file__).resolve().parents[1]


def test_collect_and_render(tmp_path: Path) -> None:
    path = tmp_path / "test.sqlite"
    with Repository(path) as repo:
        config = ExperimentConfig(name="pi</script>", generator=Relations(basis=["pi", "pi^2"]))
        new_run(repo, config.model_dump(mode="json"), ROOT)
    data = dashboard.collect(path)
    assert len(data["runs"]) == 1
    assert data["relations"] == []
    page = dashboard.render(path)
    assert "</script>" not in page.split('type="application/json">')[1].split("</script>")[0]
    assert "pi&lt;/script&gt;" in page


def test_empty_project(tmp_path: Path) -> None:
    path = tmp_path / "absent.sqlite"
    assert dashboard.collect(path)["relations"] == []
    assert not path.exists()


def test_default_dashboard_reads_experiment_stores(tmp_path: Path, monkeypatch) -> None:  # type: ignore[no-untyped-def]
    for name in ("first", "second"):
        path = tmp_path / "results" / name / "discovery.sqlite"
        with Repository(path) as repo:
            config = ExperimentConfig(name=name, generator=Relations(basis=["pi", "pi^2"]))
            new_run(repo, config.model_dump(mode="json"), ROOT)
    monkeypatch.chdir(tmp_path)
    output = tmp_path / "dashboard.html"
    assert main(["dashboard", "--out", str(output)]) == 0
    assert len(dashboard.collect(tmp_path / "results")["runs"]) == 2
    page = output.read_text()
    assert "first" in page and "second" in page
    assert "Tasks:" in page
    assert 'http-equiv="refresh"' not in page
    # Live updates poll current records and retain filters and open fractions.
    assert "const live = false" in page
    live_page = dashboard.render(tmp_path / "results", refresh=True)
    assert "const live = true" in live_page
    assert "fetch('/api/state'" in live_page
    assert not (tmp_path / "results" / "discovery.sqlite").exists()


def test_monitor_deduplicates_records_and_keeps_review_separate(tmp_path: Path) -> None:
    import json

    from genesis.core.records import now, uid
    from genesis.domains.constants.models import (
        PCF,
        Expression,
        atom,
        candidate_record,
        formula_record,
    )

    formulas = [formula_record(PCF(a=["1"], b=["1"])), formula_record(Expression(text="catalan"))]
    x, g = (atom(formula["id"]) for formula in formulas)
    candidate = candidate_record(
        [{"op": "product", "args": [x, g]}, g, x, {"op": "integer", "value": "1"}],
        ["2", "14", "1", "-13"],
    )
    for index in range(2):
        with Repository(tmp_path / str(index) / "discovery.sqlite") as repo:
            config = ExperimentConfig(
                name=f"pfq3_catalan_{index}", generator=Relations(basis=["pi", "pi^2"])
            )
            run_id = new_run(repo, config.model_dump(mode="json"), ROOT)
            repo.save_candidate(
                formulas,
                candidate,
                {
                    "id": uid(),
                    "candidate_id": candidate["id"],
                    "run_id": run_id,
                    "task_id": None,
                    "origin_key": run_id,
                    "source_id": None,
                    "input_json": {},
                    "created_at": now(),
                },
            )
    (tmp_path / "pfq3_2017_table2_review.json").write_text(
        json.dumps(
            {
                "comparisons": 1188,
                "matches": [],
                "scope": "Finite parameter set only.",
            }
        )
    )
    data = dashboard.monitor(tmp_path)
    assert len(data["runs"]) == 2
    assert len(data["candidates"]) == 1
    item = data["candidates"][0]
    assert len(item["runs"]) == 2
    assert item["levels"] == ["unverified"]
    assert item["measurements"] == []
    equation = item["equation"]
    assert "14·G" in equation and "- 13" in equation
    assert "2·x·G" in equation or "2·G·x" in equation
    assert " + x" in equation or equation.startswith("x ")
    assert data["reviews"][0]["comparisons"] == 1188
    assert "Finite parameter set" in data["reviews"][0]["scope"]
    assert data["default_scope"] == "catalan"


def test_missing_and_invalid_review_notes_do_not_stop_monitor(tmp_path: Path) -> None:
    (tmp_path / "pfq3_2017_table2_review.json").write_text("incomplete write")
    assert dashboard.monitor(tmp_path)["reviews"] == []
    assert dashboard.monitor(tmp_path)["source_needed"] is None
