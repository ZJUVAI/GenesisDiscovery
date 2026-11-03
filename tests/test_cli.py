import re

import pytest

import genesis
from genesis.cli import main


def test_version_is_set() -> None:
    assert re.match(r"^\d+\.\d+\.\d+", genesis.__version__)


def test_doctor_finds_all_dependencies(capsys: pytest.CaptureFixture[str]) -> None:
    assert main(["doctor"]) == 0
    out = capsys.readouterr().out
    assert "MISSING" not in out
    assert "python 3.12" in out


def test_command_is_required() -> None:
    with pytest.raises(SystemExit):
        main([])


def test_full_cli(tmp_path, capsys) -> None:  # type: ignore[no-untyped-def]
    import json

    config = tmp_path / "control.yaml"
    store = tmp_path / "work" / "discovery.sqlite"
    config.write_text(
        "name: cli_control\ngenerator:\n  kind: relations\n"
        '  basis: ["atan(1/2)", "atan(1/3)", "pi"]\n'
        'workers: 1\nbudget_cpu_hours: "0.02"\n'
    )
    assert main(["run", str(config), "--store", str(store)]) == 0
    run_id = capsys.readouterr().out.strip()
    assert main(["report", run_id, "--store", str(store), "--format", "json"]) == 0
    report = json.loads(capsys.readouterr().out)
    candidate_id = report["results"][0]["candidate"]["id"]
    assert report["results"][0]["strong_numeric"]
    assert report["results"][0]["formulas"]
    assert main(["verify", candidate_id, "--store", str(store)]) == 0
    capsys.readouterr()
    output = tmp_path / "export" / "data.json"
    assert main(["export", "--store", str(store), "--out", str(output)]) == 0
    other = tmp_path / "other" / "discovery.sqlite"
    assert main(["import", str(output), "--store", str(other)]) == 0
    page = tmp_path / "dashboard.html"
    assert main(["dashboard", "--store", str(other), "--out", str(page)]) == 0
    assert "cli_control" in page.read_text()
    assert main(["run", "--resume", run_id, "--store", str(store)]) == 0


def test_invalid_cli_config(tmp_path, capsys) -> None:  # type: ignore[no-untyped-def]
    config = tmp_path / "bad.yaml"
    config.write_text("name: [\n")
    assert main(["run", str(config)]) == 2
    assert "invalid YAML" in capsys.readouterr().err
