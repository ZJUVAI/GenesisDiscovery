from genesis.domains.constants import cmf
from genesis.domains.constants.cmf_constraints import (
    ConstraintSystem,
    constraint_system,
    exhaustive_grid,
    search_block,
)


def _decode(
    system: ConstraintSystem, coefficients: tuple[int, ...] | list[int]
) -> tuple[cmf.Poly2, cmf.Poly2]:
    monomials = [(monomial[0], monomial[1]) for monomial in system["monomials"]]
    basis = system["basis"]
    n = len(monomials)
    vector = [
        sum(coefficients[index] * basis[index][entry] for index in range(len(basis)))
        for entry in range(2 * n)
    ]
    return (
        {monomials[i]: vector[i] for i in range(n) if vector[i]},
        {monomials[i]: vector[n + i] for i in range(n) if vector[n + i]},
    )


def test_degree2_search_matches_exhaustive_grid() -> None:
    records, counts = search_block(2, 1)
    system = constraint_system(2)
    expected = set()
    for coefficients in exhaustive_grid(2, 1):
        f, fb = _decode(system, coefficients)
        has_mixed = any(i > 0 and j > 0 for i, j in (*f.keys(), *fb.keys()))
        if f and fb and has_mixed and cmf.is_conjugate(f, fb):
            expected.add(coefficients)

    assert {tuple(record["coefficients"]) for record in records} == expected
    assert counts["complete"] is True
    assert counts["covered_assignments"] == counts["block_assignments"] == 3**9
    assert counts["exact_replay_failures"] == 0


def test_prefix_blocks_partition_complete_degree2_grid() -> None:
    system = constraint_system(2)
    order = system["variable_order"]
    records_by_combo: set[tuple[int, ...]] = set()
    covered = 0
    for value in (-1, 0, 1):
        records, counts = search_block(2, 1, (value,))
        covered += int(counts["covered_assignments"])
        records_by_combo.update(tuple(record["coefficients"]) for record in records)
        assert all(record["coefficients"][order[0]] == value for record in records)

    full_records, full_counts = search_block(2, 1)
    assert records_by_combo == {tuple(record["coefficients"]) for record in full_records}
    assert covered == full_counts["covered_assignments"] == 3**9


def test_zeta3_control_is_found_in_its_fixed_degree3_block() -> None:
    system = constraint_system(3)
    coefficients = [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, -2, 2, -1]
    prefix = tuple(coefficients[index] for index in system["variable_order"])
    records, counts = search_block(3, 2, prefix)

    assert len(records) == 1
    assert records[0]["coefficients"] == coefficients
    assert records[0]["homogeneous"] is True
    assert records[0]["translated_homogeneous"] is True
    f = {(i, j): c for i, j, c in records[0]["f"]}
    fb = {(i, j): c for i, j, c in records[0]["fb"]}
    assert f == {(3, 0): 1, (2, 1): 2, (1, 2): 2, (0, 3): 1}
    assert fb == {(3, 0): -1, (2, 1): 2, (1, 2): -2, (0, 3): 1}
    assert cmf.is_conjugate(f, fb)
    assert counts["complete"] is True
    assert counts["block_assignments"] == counts["covered_assignments"] == 1


def test_degree3_top_equation_has_constraint_guided_factor() -> None:
    system = constraint_system(3)
    assert system["variable_order"][:3] == [13, 12, 3]
    equation = next(row for row in system["equations"] if row["monomial"] == [5, 1])
    coefficients = [0] * len(system["basis"])
    coefficients[12] = 2
    coefficients[13] = -1
    coefficients[3] = 3
    residual = sum(
        term["coefficient"] * coefficients[term["left"]] * coefficients[term["right"]]
        for term in equation["terms"]
    )
    assert residual == (coefficients[12] + 3 * coefficients[13]) * (
        coefficients[13] + coefficients[3]
    )
