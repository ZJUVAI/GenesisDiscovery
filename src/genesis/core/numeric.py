"""High-precision evaluation of expressions with mpmath at a stated precision."""

from __future__ import annotations

from collections.abc import Callable, Mapping
from fractions import Fraction

import mpmath
from mpmath import mpf

from genesis.core.expr import Add, Expr, Mul, Num, Pow, Sym, parse

GUARD_DIGITS = 15

_CONSTANTS: dict[str, Callable[[], mpf]] = {
    "pi": lambda: mpmath.pi,
    "e": lambda: mpmath.e,
    "euler": lambda: mpmath.euler,
    "catalan": lambda: mpmath.catalan,
    "phi": lambda: mpmath.phi,
}

_FUNCTIONS: dict[str, Callable[..., mpf]] = {
    "sqrt": mpmath.sqrt,
    "exp": mpmath.exp,
    "log": mpmath.log,
    "sin": mpmath.sin,
    "cos": mpmath.cos,
    "atan": mpmath.atan,
    "zeta": mpmath.zeta,
    "gamma": mpmath.gamma,
    "polylog": mpmath.polylog,
}


class EvalError(ValueError):
    """Raised for unknown names or bad calls."""


def _num(v: Fraction) -> mpf:
    return mpf(v.numerator) / mpf(v.denominator)


def _ev(e: Expr, env: Mapping[str, mpf]) -> mpf:
    if isinstance(e, Num):
        return _num(e.value)
    if isinstance(e, Sym):
        if e.name in env:
            return env[e.name]
        if e.name in _CONSTANTS:
            return _CONSTANTS[e.name]()
        raise EvalError(f"unknown name {e.name!r}")
    if isinstance(e, Add):
        return mpmath.fsum(_ev(a, env) for a in e.args)
    if isinstance(e, Mul):
        r = mpf(1)
        for a in e.args:
            r *= _ev(a, env)
        return r
    if isinstance(e, Pow):
        return _ev(e.base, env) ** _ev(e.exp, env)
    fn = _FUNCTIONS.get(e.name)
    if fn is None:
        raise EvalError(f"unknown function {e.name!r}")
    return fn(*(_ev(a, env) for a in e.args))


def evaluate(e: Expr | str, dps: int, env: Mapping[str, mpf] | None = None) -> mpf:
    """Evaluate ``e`` correct to about ``dps`` digits (guard digits are added inside)."""
    expr = parse(e) if isinstance(e, str) else e
    with mpmath.workdps(dps + GUARD_DIGITS):
        value = _ev(expr, env or {})
    with mpmath.workdps(dps):
        return +value
