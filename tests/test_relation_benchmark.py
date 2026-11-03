"""Benchmark: known integer relations must be found; random vectors must give none."""

import random

import mpmath
import pytest
from mpmath import mpf

from genesis.core.numeric import evaluate
from genesis.core.relation import find_relation, find_relation_lll

# (basis expressions, a valid relation up to sign)
BENCH: list[tuple[list[str], list[int] | None]] = [
    (["atan(1/2)", "atan(1/3)", "pi"], [4, 4, -1]),
    (["log(2)", "log(4)"], [2, -1]),
    (["log(6)", "log(2)", "log(3)"], [1, -1, -1]),
    (["polylog(2,1/2)", "pi^2", "log(2)^2"], [12, -1, 6]),
    (["zeta(2)", "pi^2"], [6, -1]),
    (["catalan", "pi*log(2)", "1"], None),  # control entry replaced below
    (["sqrt(2)", "sqrt(8)"], [2, -1]),
    (["exp(1)", "exp(2)", "1"], None),
    (["atan(1)", "pi"], [4, -1]),
    (["cos(pi/3)", "1"], [2, -1]),
    (["log(10)", "log(2)", "log(5)"], [1, -1, -1]),
    (["gamma(1/2)^2", "pi"], [1, -1]),
    (["atan(1/2)", "atan(1/5)", "atan(1/8)", "pi"], [4, 4, 4, -1]),
    (["log(12)", "log(2)", "log(3)"], [1, -2, -1]),
]
RELATIONS = [(b, r) for b, r in BENCH if r is not None]


@pytest.mark.parametrize("finder", [find_relation, find_relation_lll])
def test_benchmark_relations_recovered(finder) -> None:  # type: ignore[no-untyped-def]
    assert len(RELATIONS) >= 12
    for basis, rel in RELATIONS:
        vals = [evaluate(t, 60) for t in basis]
        got = finder(vals, 60, 1000)
        assert got is not None, basis
        assert got in (rel, [-c for c in rel]), (basis, got)


@pytest.mark.parametrize("finder", [find_relation, find_relation_lll])
def test_random_vectors_have_no_relation(finder) -> None:  # type: ignore[no-untyped-def]
    rng = random.Random(7)
    with mpmath.workdps(80):
        for _ in range(100):
            vals = [mpf(rng.getrandbits(256)) / (1 << 256) for _ in range(4)]
            assert finder(vals, 60, 1000) is None
