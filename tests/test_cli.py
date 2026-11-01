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
