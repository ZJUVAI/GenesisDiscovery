"""Constant formula definitions and immutable relation statements."""

from __future__ import annotations

import math
import re
from fractions import Fraction
from typing import Annotated, Any, Literal

from pydantic import BaseModel, ConfigDict, Field, field_validator, model_validator

from genesis.core.expr import parse, to_text
from genesis.core.records import canonical_json, digest, now

IntegerText = Annotated[str, Field(pattern=r"^(0|-?[1-9][0-9]*)$")]


class Model(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)


class Rational(Model):
    numerator: IntegerText = "0"
    denominator: IntegerText = "1"

    @model_validator(mode="after")
    def reduced(self) -> Rational:
        n, d = int(self.numerator), int(self.denominator)
        if d <= 0 or math.gcd(n, d) != 1:
            raise ValueError("rational must be reduced with a positive denominator")
        return self


class Expression(Model):
    kind: Literal["expression"] = "expression"
    definition_version: Literal[1] = 1
    syntax: Literal["genesis-expr-v1"] = "genesis-expr-v1"
    text: str

    @field_validator("text")
    @classmethod
    def canonical_text(cls, text: str) -> str:
        return to_text(parse(text))


class PCF(Model):
    kind: Literal["pcf"] = "pcf"
    definition_version: Literal[1] = 1
    b0: Rational = Rational()
    a: list[IntegerText]
    b: list[IntegerText]

    @field_validator("a", "b")
    @classmethod
    def polynomial(cls, value: list[str]) -> list[str]:
        if not value:
            raise ValueError("empty polynomial")
        while len(value) > 1 and value[-1] == "0":
            value = value[:-1]
        return value

    def polynomials(self) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return tuple(map(int, self.a)), tuple(map(int, self.b))


Definition = Expression | PCF


def definition(data: dict[str, Any]) -> Definition:
    """Validate a supported formula definition."""
    if data.get("kind") == "expression":
        return Expression.model_validate(data)
    if data.get("kind") == "pcf":
        return PCF.model_validate(data)
    raise ValueError("unsupported formula kind")


def formula_record(value: Definition) -> dict[str, Any]:
    """Build a formula record with a content identifier."""
    data = value.model_dump()
    return {
        "id": digest({"type": "formula", "definition": data}),
        "kind": value.kind,
        "definition_version": 1,
        "definition_json": data,
        "created_at": now(),
    }


def atom(formula_id: str) -> dict[str, str]:
    return {"op": "formula", "id": formula_id}


def _term(term: dict[str, Any]) -> tuple[int, dict[str, Any]]:
    op = term.get("op")
    if op == "formula" and set(term) == {"op", "id"}:
        if not isinstance(term["id"], str) or not re.fullmatch(r"sha256:[0-9a-f]{64}", term["id"]):
            raise ValueError("invalid formula identifier")
        return 1, term
    if op == "integer" and set(term) == {"op", "value"}:
        if not isinstance(term["value"], str) or not re.fullmatch(
            r"0|-?[1-9][0-9]*", term["value"]
        ):
            raise ValueError("invalid integer")
        return int(term["value"]), {"op": "integer", "value": "1"}
    if op == "product" and set(term) == {"op", "args"} and isinstance(term["args"], list):
        factor = 1
        args = []
        for a in term["args"]:
            if not isinstance(a, dict) or a.get("op") == "product":
                raise ValueError("nested product is not supported")
            c, v = _term(a)
            factor *= c
            if v["op"] == "formula":
                args.append(v)
        args.sort(key=canonical_json)
        if not args:
            return factor, {"op": "integer", "value": "1"}
        return factor, args[0] if len(args) == 1 else {"op": "product", "args": args}
    raise ValueError("invalid basis term")


def statement(basis: list[dict[str, Any]], coefficients: list[str]) -> dict[str, Any]:
    """Collect terms and normalize a fixed integer relation."""
    if len(basis) != len(coefficients) or not basis:
        raise ValueError("basis and coefficients must have equal nonzero lengths")
    terms: dict[str, tuple[dict[str, Any], int]] = {}
    for term, coefficient in zip(basis, coefficients, strict=True):
        if not isinstance(coefficient, str) or not re.fullmatch(r"0|-?[1-9][0-9]*", coefficient):
            raise ValueError("invalid integer coefficient")
        factor, normalized = _term(term)
        key = canonical_json(normalized)
        terms[key] = normalized, terms.get(key, ({}, 0))[1] + factor * int(coefficient)
    pairs = [(v, c) for _, (v, c) in sorted(terms.items()) if c]
    if not pairs:
        raise ValueError("zero relation")
    divisor = math.gcd(*(c for _, c in pairs))
    if pairs[0][1] < 0:
        divisor = -divisor
    return {"basis": [v for v, _ in pairs], "coefficients": [str(c // divisor) for _, c in pairs]}


def candidate_record(basis: list[dict[str, Any]], coefficients: list[str]) -> dict[str, Any]:
    value = statement(basis, coefficients)
    return {
        "id": digest({"type": "candidate", "definition_version": 1, "statement": value}),
        "definition_version": 1,
        "statement_json": value,
        "created_at": now(),
    }


def formula_ids(value: dict[str, Any]) -> set[str]:
    out: set[str] = set()
    for term in value["basis"]:
        for a in term["args"] if term["op"] == "product" else [term]:
            if a["op"] == "formula":
                out.add(a["id"])
    return out


def rational_value(value: Rational) -> Fraction:
    return Fraction(int(value.numerator), int(value.denominator))
