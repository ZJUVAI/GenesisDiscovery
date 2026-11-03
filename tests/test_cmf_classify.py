import sympy as sp

from genesis.domains.constants.cmf_classify import match_cubic_family


def _polynomial(expression: sp.Expr) -> dict[tuple[int, int], int]:
    x, y = sp.symbols("x y")
    return {
        (i, j): int(coefficient)
        for (i, j), coefficient in sp.Poly(sp.expand(expression), x, y).terms()
        if coefficient
    }


def test_match_cubic_family_checks_exact_centered_form() -> None:
    x, y, parameter = sp.symbols("x y L")
    f = (x + y) * (x**2 + x * y + y**2 + parameter)
    fb = (y - x) * (x**2 - x * y + y**2 + parameter)

    result = match_cubic_family(
        _polynomial(f.subs(parameter, -1)), _polynomial(fb.subs(parameter, -1))
    )

    assert result is not None
    assert result["scale"] == {"numerator": "1", "denominator": "1"}
    assert result["center_shift"] == {
        "x": {"numerator": "0", "denominator": "1"},
        "y": {"numerator": "0", "denominator": "1"},
    }
    assert result["L"] == {"numerator": "-1", "denominator": "1"}
    assert result["rational_paper_parameter_C"] == {"numerator": "1", "denominator": "1"}
    assert result["rational_transform_to_paper_member"] is True
    assert result["scope"] == "field_coefficients_only"
    assert result["replay_exact"] is True


def test_match_cubic_family_reports_rational_centering_exactly() -> None:
    x, y, parameter = sp.symbols("x y L")
    f = (x + y) * (x**2 + x * y + y**2 + parameter)
    fb = (y - x) * (x**2 - x * y + y**2 + parameter)
    moved_f = f.subs({x: x + 2, y: y - 3}, simultaneous=True)
    moved_fb = fb.subs({x: x + 2, y: y - 3}, simultaneous=True)

    result = match_cubic_family(
        _polynomial(moved_f.subs(parameter, -2)),
        _polynomial(moved_fb.subs(parameter, -2)),
    )

    assert result is not None
    assert result["center_shift"] == {
        "x": {"numerator": "-2", "denominator": "1"},
        "y": {"numerator": "3", "denominator": "1"},
    }
    assert result["L"] == {"numerator": "-2", "denominator": "1"}
    assert result["rational_paper_parameter_C"] is None
    assert result["rational_transform_to_paper_member"] is False


def test_match_cubic_family_allows_common_rational_scaling() -> None:
    x, y = sp.symbols("x y")
    f = -3 * (x + y) * (x**2 + x * y + y**2 - 1)
    fb = -3 * (y - x) * (x**2 - x * y + y**2 - 1)

    result = match_cubic_family(_polynomial(f), _polynomial(fb))

    assert result is not None
    assert result["scale"] == {"numerator": "-1", "denominator": "3"}
    assert result["L"] == {"numerator": "-1", "denominator": "1"}


def test_nonmatching_cubic_is_not_classified() -> None:
    x, y = sp.symbols("x y")
    f = (x + y) * (x**2 + x * y + y**2 - 1) + 1
    fb = (y - x) * (x**2 - x * y + y**2 - 1)

    assert match_cubic_family(_polynomial(f), _polynomial(fb)) is None
