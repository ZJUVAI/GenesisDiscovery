from fractions import Fraction

import pytest
from hypothesis import given
from hypothesis import strategies as st

from genesis.core.expr import (
    Add,
    Call,
    Expr,
    Mul,
    Num,
    ParseError,
    Pow,
    Sym,
    canonical,
    parse,
    to_text,
)


def exprs() -> st.SearchStrategy[Expr]:
    leaf = st.one_of(
        st.integers(-9, 9).map(lambda v: Num(Fraction(v))),
        st.sampled_from(["x", "y", "pi"]).map(Sym),
    )
    return st.recursive(
        leaf,
        lambda c: st.one_of(
            st.lists(c, min_size=2, max_size=3).map(lambda a: Add(tuple(a))),
            st.lists(c, min_size=2, max_size=3).map(lambda a: Mul(tuple(a))),
            st.tuples(c, st.integers(-3, 3).map(lambda v: Num(Fraction(v)))).map(lambda t: Pow(*t)),
            c.map(lambda a: Call("sqrt", (a,))),
        ),
        max_leaves=8,
    )


@given(exprs())
def test_round_trip(e: Expr) -> None:
    c = canonical(e)
    assert parse(to_text(c)) == c


@given(exprs())
def test_canonical_idempotent(e: Expr) -> None:
    assert canonical(canonical(e)) == canonical(e)


def test_commutative_equal() -> None:
    assert parse("x + y*2") == parse("2*y + x")


def test_numbers_fold() -> None:
    assert parse("1/2 + 1/3") == Num(Fraction(5, 6))
    assert parse("0.25") == Num(Fraction(1, 4))


@pytest.mark.parametrize("bad", ["__import__('os')", "x; y", "1 +", "(1", "a.b", "x**2 $"])
def test_rejects(bad: str) -> None:
    with pytest.raises(ParseError):
        parse(bad)


def test_deep_nesting_rejected() -> None:
    with pytest.raises(ParseError):
        parse("(" * 500 + "1" + ")" * 500)
