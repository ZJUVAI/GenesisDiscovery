from pathlib import Path

import pytest

from genesis.domains.constants import known, pcf

DICT = Path(__file__).parent.parent / "data" / "known" / "cohen_dictionary.txt"


@pytest.mark.slow
@pytest.mark.skipif(not DICT.exists(), reason="dictionary text not present")
def test_index_recognizes_known_fractions() -> None:
    idx = known.build_index(DICT)
    six = (0,) * 6 + (-1,)
    assert pcf.normalize(six, (5, 27, 51, 34)) in idx  # Apery
    assert pcf.normalize(six, (1, 5, 9, 6)) in idx
    assert pcf.normalize((0,) * 4 + (-2,), (1, 3, 3)) in idx  # Catalan


def test_scale_divisor() -> None:
    assert pcf._scale_divisor(6, 36) == 6
    assert pcf._scale_divisor(6, 4) == 2
    assert pcf._scale_divisor(7, 10) == 1


def test_contraction_reduces_to_brouncker() -> None:
    assert pcf.normalize((0, 0, 0, 4, 4), (2, 6, 4)) == ((0, 0, 1), (1, 2))


def test_fast_filter_finds_catalan() -> None:
    from genesis.domains.constants import fast_family as f

    targets = ["pi", "catalan", "zeta(3)"]
    f.init(targets, 6)
    rows = f.scan((2, 2, 4, 4, 6, targets, None))
    assert any(r["target"] == "catalan" and r["b"] == [1, 3, 3] for r in rows)


def test_gauss_family_contains_log3() -> None:
    from genesis.domains.constants import known

    g = known.gauss_artanh_classes(6, 6)
    assert pcf.normalize((0, 0, -1), (2, 4)) in g  # log 3 = artanh(1/2) * 2
