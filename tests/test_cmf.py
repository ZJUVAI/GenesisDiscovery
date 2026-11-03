import mpmath

from genesis.domains.constants import cmf

# arXiv 2303.09318, Example 16: the zeta(3) matrix field
F = {(3, 0): 1, (2, 1): 2, (1, 2): 2, (0, 3): 1}
FB = {(3, 0): -1, (2, 1): 2, (1, 2): -2, (0, 3): 1}


def test_zeta3_pair_is_conjugate() -> None:
    assert cmf.is_conjugate(F, FB)
    assert not cmf.is_conjugate(F, F)


def test_zeta3_field_is_conservative() -> None:
    for x, y in [(1, 1), (2, 3), (5, -2), (0, 4)]:
        assert cmf.is_conservative_at(F, FB, x, y)


def test_zeta3_row_is_euler_fraction() -> None:
    b, a = cmf.row_polys(F, FB, 0)
    assert b == [0, 0, 0, 0, 0, 0, -1]
    assert a == [1, 3, 3, 2]  # n^3 + (n+1)^3


def test_zeta3_diagonal_limit() -> None:
    v = cmf.diagonal_value(F, FB, 0, 0, 60)
    assert v is not None
    assert abs(v - (1 / float(mpmath.zeta(3)) - 1)) < 1e-12


def test_generator_rediscovers_zeta3_field() -> None:
    found = any(
        f == F or f == {k: -c for k, c in F.items()} for f, _ in cmf.symmetric_pairs(3, -1, 1, 2)
    )
    assert found


def test_homogeneous_pairs_contain_zeta3_field() -> None:
    pairs = list(cmf.homogeneous_pairs(3, 4))
    assert any(cmf.is_conjugate(f, fb) for f, fb in pairs)
    assert any(f == F and fb == FB for f, fb in pairs)
