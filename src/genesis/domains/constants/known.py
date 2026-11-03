"""Known-PCF index built from the machine-readable entries of Cohen's dictionary.

Entries look like ``[()->C, B, A]`` or ``[()->C, [b0, B], [a1, A]]`` where ``B`` and ``A`` are
polynomials in ``n`` (and a parameter ``k``). The index stores normalized ``(a, b)`` classes,
for ``k = 0..K``, whatever the constant is.
"""

from __future__ import annotations

import math
import re
from fractions import Fraction
from pathlib import Path

from genesis.core.expr import Add, Expr, Mul, Num, ParseError, Pow, Sym, free_symbols, parse
from genesis.domains.constants import pcf


def _exact(e: Expr, env: dict[str, Fraction]) -> Fraction:
    if isinstance(e, Num):
        return e.value
    if isinstance(e, Sym):
        return env[e.name]
    if isinstance(e, Add):
        return sum((_exact(a, env) for a in e.args), Fraction(0))
    if isinstance(e, Mul):
        r = Fraction(1)
        for a in e.args:
            r *= _exact(a, env)
        return r
    if isinstance(e, Pow):
        x = _exact(e.exp, env)
        if x.denominator != 1 or abs(x) > 64:
            raise ValueError("non-integer power")
        return _exact(e.base, env) ** int(x)
    raise ValueError("call not allowed")


def _split_top(s: str) -> list[str]:
    parts: list[str] = []
    cur: list[str] = []
    depth = 0
    for ch in s:
        if ch in "([":
            depth += 1
        elif ch in ")]":
            depth -= 1
        if ch == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(ch)
    parts.append("".join(cur))
    return [p.strip() for p in parts]


def _poly(text: str, k: int | dict[str, int], maxdeg: int = 12) -> tuple[Fraction, ...] | None:
    """Coefficients (low to high) of the polynomial ``text`` in n at parameter k, or None."""
    try:
        e = parse(text)
        env = {"k": Fraction(k)} if isinstance(k, int) else {x: Fraction(v) for x, v in k.items()}
        vals = [_exact(e, {**env, "n": Fraction(n)}) for n in range(maxdeg + 2)]
    except (ParseError, ValueError, KeyError, ZeroDivisionError):
        return None
    # Newton forward differences -> monomial coefficients via exact solve
    coeffs = _interpolate(vals)
    return coeffs


def _interpolate(vals: list[Fraction]) -> tuple[Fraction, ...] | None:
    m = len(vals)
    diffs = [vals[:]]
    for _ in range(m - 1):
        d = diffs[-1]
        diffs.append([d[i + 1] - d[i] for i in range(len(d) - 1)])
    # Newton form sum_j diffs[j][0] * C(n, j); convert to monomials
    poly = [Fraction(0)] * m
    basis = [Fraction(1)]  # C(n, j) as monomial coefficients
    for j in range(m):
        c = diffs[j][0]
        for i, bc in enumerate(basis):
            poly[i] += c * bc
        # next binomial: C(n, j+1) = C(n, j) * (n - j) / (j + 1)
        nb = [Fraction(0)] * (len(basis) + 1)
        for i, bc in enumerate(basis):
            nb[i + 1] += bc / (j + 1)
            nb[i] -= bc * j / (j + 1)
        basis = nb
    while poly and poly[-1] == 0:
        poly.pop()
    if len(poly) > m - 2:
        return None
    return tuple(poly) or (Fraction(0),)


def _entries(text: str) -> list[list[str]]:
    out = []
    for m in re.finditer(r"\[\(\)->", text):
        i, depth = m.start(), 0
        for j in range(i, min(len(text), i + 2000)):
            if text[j] == "[":
                depth += 1
            elif text[j] == "]":
                depth -= 1
                if depth == 0:
                    out.append(_split_top(text[i + 1 : j].replace("\n", "")))
                    break
    return out


def _tail(item: str) -> str:
    item = item.strip()
    if item.startswith("["):
        parts = _split_top(item[1:-1])
        return parts[-1] if len(parts) > 1 else parts[0]
    return item


def build_index(
    path: str | Path, kmax: int = 6, pmin: int = -3, pmax: int = 5
) -> set[tuple[pcf.Poly, pcf.Poly]]:
    """Normalized ``(a, b)`` pairs found in the dictionary text.

    Free parameters (any name except ``n``) take every integer value in ``pmin..pmax``
    (at most 3 parameters per entry; ``k`` runs over ``0..kmax``).
    """
    import itertools

    text = Path(path).read_text(encoding="utf-8", errors="ignore")
    index: set[tuple[pcf.Poly, pcf.Poly]] = set()
    for parts in _entries(text):
        if len(parts) < 3:
            continue
        b_txt, a_txt = _tail(parts[1]), _tail(parts[2])
        try:
            names = sorted((free_symbols(parse(b_txt)) | free_symbols(parse(a_txt))) - {"n"})
        except ParseError:
            continue
        if len(names) > 3:
            continue
        ranges = [range(-kmax, kmax + 1) if x == "k" else range(pmin, pmax + 1) for x in names]
        for vals in itertools.product(*ranges):
            env = dict(zip(names, vals, strict=True))
            bf, af = _poly(b_txt, env), _poly(a_txt, env)
            if bf is None or af is None or all(c == 0 for c in af):
                continue
            # (a, b) ~ (L^2 a, L b): clear denominators
            lcm = 1
            for c in (*af, *bf):
                lcm = lcm * c.denominator // math.gcd(lcm, c.denominator)
            a = tuple(int(c * lcm * lcm) for c in af)
            b = tuple(int(c * lcm) for c in bf)
            # same convention for list and plain entries: b_o(n) = B(n+1), a_o(n) = A(n)
            b = pcf._shift(b, 1)
            try:
                index.add(pcf.normalize(a, b))
            except (ValueError, ZeroDivisionError):
                continue
    return index


def gauss_artanh_classes(pmax: int = 24, qmax: int = 24) -> set[tuple[pcf.Poly, pcf.Poly]]:
    """Gauss's fraction for log((1+z)/(1-z)) at z = p/q: a = -p^2 n^2, b = q (2n + 1 + 2j).

    The index shift ``j`` covers the different start conventions. This family has a free
    rational parameter, so the integer-parameter dictionary index cannot list it.
    """
    out: set[tuple[pcf.Poly, pcf.Poly]] = set()
    for p in range(1, pmax + 1):
        for q in range(1, qmax + 1):
            for j in range(-3, 4):
                out.add(pcf.normalize((0, 0, -p * p), (q * (1 + 2 * j), 2 * q)))
    return out


def lookup_hints(
    candidate_id: str,
    repository: object,
    dictionary: Path,
    kmax: int = 6,
    pmin: int = -3,
    pmax: int = 5,
) -> list[dict[str, object]]:
    """Save index hints with their source and range. Do not set an evidence level."""
    from genesis.core.records import now, uid
    from genesis.domains.constants.models import PCF, definition, formula_ids
    from genesis.domains.constants.repository import Repository

    if not isinstance(repository, Repository):
        raise TypeError("a constants repository is required")
    if kmax < 0 or pmin > pmax:
        raise ValueError("invalid dictionary parameter range")
    index = build_index(dictionary, kmax, pmin, pmax)
    candidate = repository.store.get("candidate", id=candidate_id)
    artifact_id = repository.artifact(dictionary.read_bytes(), "text/plain")
    sources = repository.store.records("source", artifact_id=artifact_id)
    if sources:
        source_id = sources[0]["id"]
    else:
        source_id = uid()
        repository.store.put(
            "source",
            {
                "id": source_id,
                "kind": "dictionary",
                "title": dictionary.name,
                "url": None,
                "accessed_at": now(),
                "artifact_id": artifact_id,
                "created_at": now(),
            },
        )
    hints: list[dict[str, object]] = []
    for fid in sorted(formula_ids(candidate["statement_json"])):
        formula = definition(repository.store.get("formula", id=fid)["definition_json"])
        if not isinstance(formula, PCF):
            continue
        a, b = formula.polynomials()
        if pcf.normalize(a, b) not in index:
            continue
        hint = {
            "formula_id": fid,
            "dictionary_hash": artifact_id,
            "k_range": [-kmax, kmax],
            "parameter_range": [pmin, pmax],
            "normalizer": "heuristic-v1",
            "target_checked": False,
            "conclusion": "possible_match",
            "certificate": None,
        }
        hints.append(hint)
        if any(
            e["details_json"] == hint
            for e in repository.store.records(
                "evidence", candidate_id=candidate_id, kind="known_match"
            )
        ):
            continue
        repository.store.put(
            "evidence",
            {
                "id": uid(),
                "candidate_id": candidate_id,
                "kind": "known_match",
                "numeric_check_id": None,
                "source_id": source_id,
                "details_json": hint,
                "artifact_id": None,
                "replay_status": "unverified",
                "created_at": now(),
            },
        )
    return hints
