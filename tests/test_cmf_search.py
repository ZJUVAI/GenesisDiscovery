from fractions import Fraction

from genesis.domains.constants import cmf
from genesis.domains.constants.cmf_search import (
    _has_bounded_homogeneous_shift,
    canonical_pair_key,
    diagonal_polys,
    sample_pairs,
)

F = {(3, 0): 1, (2, 1): 2, (1, 2): 2, (0, 3): 1}
FB = {(3, 0): -1, (2, 1): 2, (1, 2): -2, (0, 3): 1}


def test_sample_pairs_is_deterministic_and_bounded() -> None:
    first, first_counts = sample_pairs(2, 2, 100, 17)
    second, second_counts = sample_pairs(2, 2, 100, 17)

    assert first == second
    assert first_counts == second_counts
    assert first_counts["sampled"] == 100
    assert first_counts["accepted"] == len(first)
    assert (
        sum(
            first_counts[key]
            for key in (
                "zero",
                "trivial",
                "homogeneous",
                "translated_homogeneous",
                "not_conjugate",
                "duplicate_shift_class",
                "accepted",
            )
        )
        == 100
    )
    assert all(cmf.is_conjugate(_decode(row["f"]), _decode(row["fb"])) for row in first)


def test_sample_size_is_capped_by_grid_size() -> None:
    pairs, counts = sample_pairs(1, 1, 10_000, 2)
    assert counts["sampled"] == counts["grid_size"]
    assert counts["accepted"] == len(pairs)


def test_pair_key_deduplicates_only_translations_inside_bound() -> None:
    f = {(1, 0): 1, (0, 0): 2}
    fb = {(1, 0): -1, (0, 0): 3}
    moved_f = cmf._shift(f, 1, -1)
    moved_fb = cmf._shift(fb, 1, -1)

    assert set(canonical_pair_key(f, fb, 1)) & set(canonical_pair_key(moved_f, moved_fb, 1))
    assert not (set(canonical_pair_key(f, fb, 0)) & set(canonical_pair_key(moved_f, moved_fb, 0)))


def test_pair_key_matches_shifted_zeta3_field_within_bound() -> None:
    moved_f = cmf._shift(F, 1, -1)
    moved_fb = cmf._shift(FB, 1, -1)

    assert set(canonical_pair_key(F, FB, 1)) & set(canonical_pair_key(moved_f, moved_fb, 1))
    assert _has_bounded_homogeneous_shift(moved_f, moved_fb, 1)


def test_diagonal_polys_are_exact_integers_and_shift_with_path() -> None:
    a, b = diagonal_polys(F, FB)
    shifted_a, shifted_b = diagonal_polys(F, FB, 1, 0)

    assert all(type(value) is int for value in a + b + shifted_a + shifted_b)
    assert any(a)
    assert any(b)
    assert (a, b) != (shifted_a, shifted_b)


def test_diagonal_raw_recurrence_matches_product_second_columns() -> None:
    products = [[1, 0], [0, 1]]
    transfers: list[list[list[int]]] = []
    columns: list[list[int]] = []
    for n in range(1, 6):
        transfer = cmf.mat_mul(cmf.mx(F, FB, n, n), cmf.my(F, FB, n + 1, n))
        transfers.append(transfer)
        products = cmf.mat_mul(products, transfer)
        columns.append([products[0][1], products[1][1]])

    for index in range(2, len(columns)):
        current = transfers[index]
        previous = transfers[index - 1]
        a_previous, b_previous = previous[0][0], previous[0][1]
        b_current, d_current = current[0][1], current[1][1]
        determinant_previous = previous[0][0] * previous[1][1] - previous[0][1] * previous[1][0]
        first_factor = Fraction(d_current) + Fraction(b_current * a_previous, b_previous)
        second_factor = Fraction(b_current * determinant_previous, b_previous)
        expected = [
            first_factor * columns[index - 1][entry] - second_factor * columns[index - 2][entry]
            for entry in range(2)
        ]
        assert columns[index] == expected


def _decode(entries: list[list[int]]) -> cmf.Poly2:
    return {(i, j): value for i, j, value in entries}
