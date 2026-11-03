"""Safe expression tree: parser (no eval), canonical form, printing.

Grammar: numbers (integer or decimal), names, ``+ - * / ^``, parentheses, calls ``f(a, b)``.
Subtraction and division are rewritten to ``Add`` / ``Mul`` / ``Pow`` at parse time.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from fractions import Fraction

MAX_INPUT_LENGTH = 10_000
MAX_DEPTH = 100


class ParseError(ValueError):
    """Raised for text the parser does not accept."""


@dataclass(frozen=True, slots=True)
class Num:
    value: Fraction


@dataclass(frozen=True, slots=True)
class Sym:
    name: str


@dataclass(frozen=True, slots=True)
class Add:
    args: tuple[Expr, ...]


@dataclass(frozen=True, slots=True)
class Mul:
    args: tuple[Expr, ...]


@dataclass(frozen=True, slots=True)
class Pow:
    base: Expr
    exp: Expr


@dataclass(frozen=True, slots=True)
class Call:
    name: str
    args: tuple[Expr, ...]


Expr = Num | Sym | Add | Mul | Pow | Call

_TOKEN = re.compile(r"\s*(?:(\d+(?:\.\d+)?)|([A-Za-z_][A-Za-z_0-9]*)|(.))")


def _tokenize(text: str) -> list[tuple[str, str]]:
    if len(text) > MAX_INPUT_LENGTH:
        raise ParseError("input too long")
    tokens: list[tuple[str, str]] = []
    pos = 0
    text = text.rstrip()
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        if m is None:
            raise ParseError(f"bad input at {pos}")
        num, name, op = m.groups()
        if num is not None:
            tokens.append(("num", num))
        elif name is not None:
            tokens.append(("name", name))
        else:
            if op not in "+-*/^(),":
                raise ParseError(f"unexpected character {op!r}")
            tokens.append(("op", op))
        pos = m.end()
    return tokens


class _Parser:
    def __init__(self, tokens: list[tuple[str, str]]) -> None:
        self.tokens = tokens
        self.i = 0
        self.depth = 0

    def peek(self) -> tuple[str, str] | None:
        return self.tokens[self.i] if self.i < len(self.tokens) else None

    def take(self) -> tuple[str, str]:
        tok = self.peek()
        if tok is None:
            raise ParseError("unexpected end of input")
        self.i += 1
        return tok

    def expect(self, op: str) -> None:
        if self.take() != ("op", op):
            raise ParseError(f"expected {op!r}")

    def parse(self) -> Expr:
        e = self.sum()
        if self.peek() is not None:
            raise ParseError("trailing input")
        return e

    def sum(self) -> Expr:
        terms = [self.product()]
        while (t := self.peek()) in (("op", "+"), ("op", "-")):
            self.take()
            rhs = self.product()
            terms.append(rhs if t == ("op", "+") else Mul((Num(Fraction(-1)), rhs)))
        return terms[0] if len(terms) == 1 else Add(tuple(terms))

    def product(self) -> Expr:
        factors = [self.unary()]
        while (t := self.peek()) in (("op", "*"), ("op", "/")):
            self.take()
            rhs = self.unary()
            factors.append(rhs if t == ("op", "*") else Pow(rhs, Num(Fraction(-1))))
        return factors[0] if len(factors) == 1 else Mul(tuple(factors))

    def unary(self) -> Expr:
        if self.peek() == ("op", "-"):
            self.take()
            return Mul((Num(Fraction(-1)), self.unary()))
        if self.peek() == ("op", "+"):
            self.take()
            return self.unary()
        return self.power()

    def power(self) -> Expr:
        base = self.atom()
        if self.peek() == ("op", "^"):
            self.take()
            self.depth += 1
            if self.depth > MAX_DEPTH:
                raise ParseError("nesting too deep")
            exp = self.unary()
            self.depth -= 1
            return Pow(base, exp)
        return base

    def atom(self) -> Expr:
        kind, val = self.take()
        if kind == "num":
            return Num(Fraction(val))
        if kind == "name":
            if self.peek() == ("op", "("):
                self.take()
                args: list[Expr] = []
                if self.peek() != ("op", ")"):
                    args.append(self.sum())
                    while self.peek() == ("op", ","):
                        self.take()
                        args.append(self.sum())
                self.expect(")")
                return Call(val, tuple(args))
            return Sym(val)
        if (kind, val) == ("op", "("):
            self.depth += 1
            if self.depth > MAX_DEPTH:
                raise ParseError("nesting too deep")
            e = self.sum()
            self.depth -= 1
            self.expect(")")
            return e
        raise ParseError(f"unexpected token {val!r}")


def parse(text: str) -> Expr:
    """Parse text into an expression and put it in canonical form."""
    return canonical(_Parser(_tokenize(text)).parse())


def _key(e: Expr) -> str:
    return to_text(e)


def canonical(e: Expr) -> Expr:
    """Canonical form: flat, sorted, numeric parts folded. Idempotent."""
    if isinstance(e, Num | Sym):
        return e
    if isinstance(e, Call):
        return Call(e.name, tuple(canonical(a) for a in e.args))
    if isinstance(e, Pow):
        b, x = canonical(e.base), canonical(e.exp)
        if isinstance(x, Num):
            if x.value == 1:
                return b
            if x.value == 0:
                return Num(Fraction(1))
            if (
                isinstance(b, Num)
                and x.value.denominator == 1
                and abs(x.value) <= 64
                and (b.value != 0 or x.value > 0)
            ):
                return Num(b.value**x.value.numerator)
        return Pow(b, x)
    if isinstance(e, Add):
        flat: list[Expr] = []
        const = Fraction(0)
        for a in (canonical(a) for a in e.args):
            for t in a.args if isinstance(a, Add) else (a,):
                if isinstance(t, Num):
                    const += t.value
                else:
                    flat.append(t)
        if const != 0:
            flat.append(Num(const))
        flat.sort(key=_key)
        if not flat:
            return Num(Fraction(0))
        return flat[0] if len(flat) == 1 else Add(tuple(flat))
    # Mul
    mflat: list[Expr] = []
    coeff = Fraction(1)
    for a in (canonical(a) for a in e.args):
        for t in a.args if isinstance(a, Mul) else (a,):
            if isinstance(t, Num):
                coeff *= t.value
            else:
                mflat.append(t)
    if coeff == 0:
        return Num(Fraction(0))
    mflat.sort(key=_key)
    if coeff != 1 or not mflat:
        mflat.insert(0, Num(coeff))
    return mflat[0] if len(mflat) == 1 else Mul(tuple(mflat))


def _num_text(v: Fraction) -> str:
    return str(v.numerator) if v.denominator == 1 else f"{v.numerator}/{v.denominator}"


def to_text(e: Expr) -> str:
    """Print an expression. ``parse(to_text(e)) == e`` for canonical ``e``."""
    if isinstance(e, Num):
        return _num_text(e.value)
    if isinstance(e, Sym):
        return e.name
    if isinstance(e, Call):
        return f"{e.name}({', '.join(to_text(a) for a in e.args)})"
    if isinstance(e, Add):
        return " + ".join(f"({to_text(a)})" if isinstance(a, Add) else to_text(a) for a in e.args)
    if isinstance(e, Mul):
        return "*".join(_wrap(a) for a in e.args)
    return f"{_wrap(e.base)}^{_wrap(e.exp)}"


def _wrap(e: Expr) -> str:
    s = to_text(e)
    if isinstance(e, Sym | Call) or (
        isinstance(e, Num) and e.value.denominator == 1 and e.value >= 0
    ):
        return s
    return f"({s})"


def free_symbols(e: Expr) -> frozenset[str]:
    """Names used as symbols (not call names)."""
    if isinstance(e, Num):
        return frozenset()
    if isinstance(e, Sym):
        return frozenset({e.name})
    if isinstance(e, Pow):
        return free_symbols(e.base) | free_symbols(e.exp)
    out: frozenset[str] = frozenset()
    for a in e.args:
        out |= free_symbols(a)
    return out
