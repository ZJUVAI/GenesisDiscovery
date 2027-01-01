"""Reduce formal sums by partial fractions and exact sparse elimination."""

import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

SHIFTS = [
    (1, 1),
    (2, -1),
    (2, 1),
    (3, -2),
    (3, -1),
    (3, 1),
    (3, 2),
    (4, -3),
    (4, -1),
    (4, 1),
    (6, -5),
    (6, -1),
]


def atoms(row):
    _, _, _, _, i, j, u, v, _, _, _, _q, *more = row
    yield i, u
    if v:
        yield j, v
    if more:
        yield tuple(more)


def vector(row):
    e, a, b, s, _, _, u, v, zero, name, p, q, *_ = row
    result = defaultdict(F)
    base = (tuple(e), a, b)

    def split(s, m, d, r, c):
        # 1/(n^s L^r) = (1/(n^s L^(r-1)) - m/(n^(s-1) L^r))/d, L=mn+d.
        if r == 0:
            result[base + ("n", s)] += c
        elif s == 0:
            result[base + ("shift", m, d, r)] += c
        else:
            split(s, m, d, r - 1, c / d)
            split(s - 1, m, d, r, -m * c / d)

    for i, weight in atoms(row):
        c = F(weight * q, p)
        if i < 7:
            result[base + ("n", s + i - 1)] += c
        elif i < 19:
            result[base + ("harmonic", s, i)] += c
        else:
            split(s, *SHIFTS[(i - 19) % 12], 1 + (i - 19) // 12, c)
    if zero:
        result[("constant",)] += F(q * (v or u), p)
    result[("target", name)] -= 1
    return {k: v for k, v in result.items() if v}


def reduce_rows(sources):
    pivots = {}
    signatures = {}
    for label, source in sources:
        rows = [json.loads(t) for t in source.read_text().splitlines()]
        rows.sort(
            key=lambda obj: (
                len(vector(obj["row"])),
                abs(obj["row"][6]) + abs(obj["row"][7]),
                str(obj["row"]),
            )
        )
        for rec in rows:
            if rec["level"] != "numeric":
                raise ValueError(rec)
            vec = vector(rec["row"])
            signature = frozenset(vec.items())
            rec["source"] = label
            if signature in signatures:
                rec["group"] = "repeat"
            else:
                signatures[signature] = True
                while vec:
                    col = min(vec, key=str)
                    factor = vec[col]
                    if col not in pivots:
                        pivots[col] = {k: v / factor for k, v in vec.items()}
                        rec.update(group="retained", id=len(pivots))
                        break
                    for k, v in pivots[col].items():
                        vec[k] = vec.get(k, 0) - factor * v
                        if not vec[k]:
                            del vec[k]
                else:
                    rec["group"] = "combination"
            yield rec


if __name__ == "__main__":
    root = Path(sys.argv[1])
    counts = Counter()
    for rec in reduce_rows(
        [
            (x, root / y)
            for x, y in [
                ("base", "hits.jsonl"),
                ("shift", "extended-hits.jsonl"),
                ("adaptive", "grow-hits.jsonl"),
            ]
        ]
    ):
        counts[rec["source"], rec["group"]] += 1
        print(json.dumps(rec))
    print(counts, file=sys.stderr)
