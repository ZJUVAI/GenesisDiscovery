"""Stable record encoding shared by stores and domains."""

from __future__ import annotations

import hashlib
import json
from datetime import UTC, datetime
from typing import Any
from uuid import uuid4


def now() -> str:
    """Return a UTC time with microseconds."""
    return datetime.now(UTC).isoformat(timespec="microseconds").replace("+00:00", "Z")


def uid() -> str:
    """Return a new event identifier."""
    return str(uuid4())


def canonical_json(value: Any) -> str:
    """Encode a definition without floating point values."""

    def visit(item: Any) -> None:
        if isinstance(item, float):
            raise ValueError("floating point values are not allowed in definitions")
        if isinstance(item, dict):
            if any(not isinstance(k, str) for k in item):
                raise ValueError("object keys must be text")
            for v in item.values():
                visit(v)
        elif isinstance(item, list | tuple):
            for v in item:
                visit(v)

    visit(value)
    return json.dumps(
        value, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False
    )


def digest(value: Any) -> str:
    """Return the SHA-256 identifier of a canonical definition."""
    return "sha256:" + hashlib.sha256(canonical_json(value).encode()).hexdigest()


def loads(text: str) -> Any:
    """Read JSON and reject duplicate keys and non-finite numbers."""

    def pairs(items: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for key, value in items:
            if key in out:
                raise ValueError(f"duplicate JSON key: {key}")
            out[key] = value
        return out

    def invalid(value: str) -> None:
        raise ValueError(f"invalid JSON number: {value}")

    return json.loads(text, object_pairs_hook=pairs, parse_constant=invalid)
