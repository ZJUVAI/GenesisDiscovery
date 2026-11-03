"""Bounded worker scheduling. Workers compute; the parent commits records."""

from __future__ import annotations

import os
import time
from collections.abc import Callable, Iterable
from multiprocessing import get_context
from typing import Any


class BudgetReached(Exception):
    """The run has no remaining time budget."""


def dispatch(
    jobs: Iterable[dict[str, Any]],
    execute: Callable[..., dict[str, Any]],
    context: Any,
    workers: int,
    seconds: float,
    start: Callable[[dict[str, Any]], None],
    complete: Callable[[dict[str, Any], dict[str, Any]], None],
    heartbeat: Callable[[], None],
    fail: Callable[[dict[str, Any], Exception], None],
) -> None:
    """Poll at most once per second and stop long jobs at the budget boundary."""
    if not 1 <= workers <= 48:
        raise ValueError("workers must be in 1..48")
    os.environ["OMP_NUM_THREADS"] = "1"
    deadline = time.monotonic() + max(0, seconds)
    # Spawn prevents inherited numerical contexts and database connections.
    pool = get_context("spawn").Pool(workers)
    active: list[tuple[dict[str, Any], Any]] = []
    iterator = iter(jobs)
    exhausted = False
    try:
        while active or not exhausted:
            if time.monotonic() >= deadline:
                raise BudgetReached
            while len(active) < workers and not exhausted:
                try:
                    job = next(iterator)
                except StopIteration:
                    exhausted = True
                    break
                start(job)
                active.append((job, pool.apply_async(execute, (job["parameters_json"], context))))
            ready = [(job, result) for job, result in active if result.ready()]
            for job, result in ready:
                try:
                    value = result.get()
                except Exception as error:
                    fail(job, error)
                    raise
                complete(job, value)
                active.remove((job, result))
            heartbeat()
            if active and not ready:
                time.sleep(min(1.0, max(0, deadline - time.monotonic())))
        pool.close()
    except BaseException:
        pool.terminate()
        raise
    finally:
        pool.join()
