"""The budget monitor must stop a worker before its task returns."""

import time
from typing import Any

import pytest

from genesis.core.run import BudgetReached, dispatch


def wait_task(parameters: dict[str, Any], context: Any) -> dict[str, Any]:
    time.sleep(10)
    return {}


def test_budget_stops_long_task() -> None:
    completed = []
    started: list[dict[str, Any]] = []
    before = time.monotonic()
    with pytest.raises(BudgetReached):
        dispatch(
            [{"parameters_json": {}}],
            wait_task,
            None,
            1,
            1,
            started.append,
            lambda *a: completed.append(a),
            lambda: None,
            lambda *a: None,
        )
    assert time.monotonic() - before < 5
    assert len(started) == 1
    assert completed == []
