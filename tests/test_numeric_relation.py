import mpmath

from genesis.core.numeric import evaluate
from genesis.core.relation import find_relation
from genesis.core.verify import CheckPolicy, verify


def test_known_constants_1000_digits() -> None:
    with mpmath.workdps(1010):
        assert abs(evaluate("pi", 1000) - mpmath.pi) < mpmath.mpf(10) ** -999
        assert abs(evaluate("zeta(3)", 1000) - mpmath.zeta(3)) < mpmath.mpf(10) ** -999
        assert abs(evaluate("catalan", 1000) - mpmath.catalan) < mpmath.mpf(10) ** -999


def test_pslq_finds_log2_machin_like() -> None:
    # pi/4 = atan(1); atan(1/2) + atan(1/3) = pi/4
    vals = [evaluate(t, 60) for t in ("atan(1/2)", "atan(1/3)", "pi")]
    assert find_relation(vals, 60) in ([4, 4, -1], [-4, -4, 1])


def test_negative_controls() -> None:
    import random

    rng = random.Random(1)
    for _ in range(30):
        vals = [mpmath.mpf(rng.random()) for _ in range(4)]
        assert find_relation(vals, 50, 1000) is None


def test_two_precision_check() -> None:
    def b(dps: int) -> list[mpmath.mpf]:
        return [evaluate("atan(1/2)", dps), evaluate("atan(1/3)", dps), evaluate("pi", dps)]

    assert verify(lambda dps: (b(dps), {}), [4, 4, -1], CheckPolicy()).status == "passed"
    assert verify(lambda dps: (b(dps), {}), [4, 4, -2], CheckPolicy()).status == "failed"
