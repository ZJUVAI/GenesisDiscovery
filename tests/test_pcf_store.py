from fractions import Fraction

import mpmath

from genesis.domains.constants import pcf


def test_golden_ratio_pcf() -> None:
    v = pcf.value((1,), (1,), 50)
    assert v is not None
    with mpmath.workdps(60):
        assert abs(v[0] - 1 / mpmath.phi) < mpmath.mpf(10) ** -49


def test_shift_normalize() -> None:
    a, b = (1, 2, 1), (1, 2)
    assert pcf.normalize(a, b) == pcf.normalize(pcf._shift(a, 1), pcf._shift(b, 1))


def test_same_parity_agreement_does_not_hide_adjacent_disagreement() -> None:
    size = 10**100
    a, b = (1 - size, size), (1,)
    cs = pcf.convergents(a, b, (32, 63, 64))
    half, adjacent, last = (Fraction(*cs[n]) for n in (32, 63, 64))
    # The previous depth-only rule accepts this pair at 40 digits.
    assert abs(half - last) < Fraction(1, 10**50)
    assert abs(adjacent - last) > Fraction(1, 100)
    assert pcf.value(a, b, 40, max_depth=128) is None


def test_constant_enclosure_has_exact_root_bounds() -> None:
    for a, b in ((1, 1), (7, 3), (123, 2)):
        result = pcf.value((a,), (b,), 60)
        assert result is not None
        bounds = pcf.constant_enclosure((a,), (b,), result[1])
        assert bounds is not None
        lower, upper = bounds
        assert 0 <= lower < upper
        assert lower * lower + b * lower - a <= 0
        assert upper * upper + b * upper - a >= 0
        assert upper - lower <= Fraction(1, 10**70)
    assert pcf.constant_enclosure((1, 1), (1,), 64) is None
    assert pcf.constant_enclosure((-1,), (3,), 64) is None
