"""Replay each odd denominator identity and check a finite interval separately."""

import json
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
if __name__ == "__main__":
    sys.path.insert(0, str(HERE))
from replay_orders import batch, decode


def training():
    cases = json.loads((HERE / "reverse_log.json").read_text())["cases"]
    return [
        next(w for j, k, _, w in cases if j == h and k == 2 * h + 1)
        for h in range(1, 4)
    ]


def points():
    return [
        (h, d, F(1, k))
        for h in range(1, 13)
        for d in range(-15, 16, 2)
        if h * abs(d) <= 72
        for k in (2 * h + 1, 2 * h + 3)
    ]


def direct(h, d, r, g):
    t = r * r
    z = t * (1 - t) ** (2 * h)
    j = 2 * h + 1
    ratio = z * F(j**j, (j - 1) ** (j - 1))
    a, b = map(decode, (g["rational"], g["log"]))
    if (d > 0) != (b == 0) or not 0 < ratio < 1:
        raise ValueError("wrong support or tail ratio")
    log = F()
    tail = 2 * r / (1 - t)
    power = r
    eps = F(1, 10**32)

    i = 0
    while abs(b) * tail > eps:
        log += 2 * power / (2 * i + 1)
        power *= t
        tail *= t
        i += 1
    total = F()
    n = 0
    remainder = ratio / (1 - ratio)
    while remainder > eps:
        n += 1
        total += comb(j * n, n) * z**n / (2 * n + d)
        remainder *= ratio
    if abs(total - a - b * log) > remainder + abs(b) * tail:
        raise ValueError("disjoint intervals")
    return n, i


def check(data):
    if data["parents"] != training():
        raise ValueError("wrong parents")
    sources = json.loads((HERE / "reverse_log.json").read_text())["cases"]
    parents = {
        str(h): [goals[0], w] for h, k, goals, w in sources if h <= 3 and k == 2 * h + 1
    }
    if len(parents) != 3:
        raise ValueError("missing parent")
    batch("binomial_log", parents)
    rule = data["rule"]
    cases = points()
    items = {}
    lookup = {}
    for i, ((h, d, r), g) in enumerate(zip(cases, data["goals"], strict=True)):
        if (g["h"], g["shift"], decode(g["r"])) != (h, d, r):
            raise ValueError("wrong input")
        items[str(i)] = (g, rule)
        lookup[h, d, r] = g
    if len(lookup) != len(cases):
        raise ValueError("duplicate point")
    batch("odd", items)
    counts = [direct(h, d, r, g) for (h, d, r), g in lookup.items()]
    # Recover both old linear combinations at all common arguments.
    recovered = 0
    for h, k, goals, _ in sources:
        r = F(1, k)
        if (h, 1, r) not in lookup:
            continue
        x, y = lookup[h, -1, r], lookup[h, 1, r]
        for g in goals:
            w, m, p = map(decode, g["weights"])
            if (
                w * (1 / (1 - (2 * h + 1) * r * r) - 1)
                + m * decode(x["rational"])
                + p * decode(y["rational"])
                != decode(g["offset"])
                or m * decode(x["log"]) != decode(g["multiple"])
                or decode(g["argument"]) != (1 + r) / (1 - r)
                or decode(g["z"]) != (r * (1 - r * r) ** h) ** 2
            ):
                raise ValueError("old sum mismatch")
            recovered += 1
    print(rule)
    print(
        len(cases),
        "replayed,",
        sum(abs(d) > 1 for _, d, _ in cases),
        "beyond shifts +/-1,",
        recovered,
        "old combinations",
    )
    print(
        "max terms",
        max(a for a, b in counts),
        "series,",
        max(b for a, b in counts),
        "log",
    )


if __name__ == "__main__":
    check(json.loads((HERE / "odd.json").read_text()))
