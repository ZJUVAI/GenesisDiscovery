"""Replay odd-denominator parents and certify a second integration."""

from copy import deepcopy
from fractions import Fraction as F
from math import comb
from pathlib import Path
import gzip, json
from replay_orders import decode, batch
from replay_odd import check as replay_odd
from replay_wick import check, require

HERE = Path(__file__).resolve().parent


def interval(g, w):
    h, d, r = g["h"], g["shift"], decode(g["r"])
    j = 2 * h + 1
    z = r * r * (1 - r * r) ** (j - 1)
    rate = z * F(j**j, (j - 1) ** (j - 1))
    require(0 < rate < 1, "branch")
    eps = F(1, 10**32)
    remainder = rate / (1 - rate)
    partial = F()
    n = 0
    while remainder > eps:
        n += 1
        partial += comb(j * n, n) * z**n / (2 * n + d) ** 2
        remainder *= rate
    a, b = F(w["offset"]), F(w["log"])
    value = a
    t = r
    i = 0
    while abs(b) * 2 * t / (1 - r * r) > eps:
        value += 2 * b * t / (2 * i + 1)
        t *= r * r
        i += 1
    require(
        abs(value - partial) <= remainder + abs(b) * 2 * t / (1 - r * r),
        "interval mismatch",
    )


def load(search):
    source = json.loads((HERE.parent / "odd.json").read_bytes())
    replay_odd(source)
    reverse = json.loads((HERE.parent / "reverse_log.json").read_bytes())["cases"]
    batch(
        "binomial_log",
        {
            f"{h}-{k}-{i}": (g, w)
            for h, k, pair, w in reverse
            for i, g in enumerate(pair)
        },
    )
    parents = [(g, source["rule"]) for g in source["goals"] if g["shift"] > 0]
    path = HERE / "squares.json.gz"
    rows = (
        check("../odd_square", parents)
        if search
        else json.loads(gzip.decompress(path.read_bytes()))
    )
    good = []
    bad = []
    for (g, rule), w in zip(parents, rows, strict=True):
        require(w is not None, "search failure")
        good.append((g, rule, w))
        for key in ["offset", "log", "atanh", "poly"]:
            changed = deepcopy(w)
            if key == "poly":
                changed[key][-1] = str(F(w[key][-1]) + 1)
            else:
                changed[key] = str(F(w[key]) + 1)
            bad.append((g, rule, changed))
        bad.append((dict(g, shift=g["shift"] + 2), rule, w))
    require(
        len(good) == 138
        and check("odd_square", good + bad) == [True] * len(good) + [False] * len(bad),
        "square replay",
    )
    for g, _, w in good:
        interval(g, w)
    print(len(good), "squares", len(bad), "changes rejected")
    if search:
        if path.exists():
            require(
                json.loads(gzip.decompress(path.read_bytes())) == rows,
                "changed squares",
            )
        else:
            path.write_bytes(
                gzip.compress(json.dumps(rows, separators=(",", ":")).encode(), mtime=0)
            )
    return source, reverse, good


def insert(con, search, digest, compact, proofs):
    source, reverse, good = load(search)

    def add(key, target, kind, statement, location, method, w):
        con.execute(
            "INSERT INTO formula(id,target,level,kind,statement,origin) VALUES(?,?,'proved',?,?,?)",
            (key, target, kind, compact(statement), location),
        )
        con.execute("INSERT INTO proof VALUES(?,?,?)", (key, method, digest(w)))

    def link(a, b, op):
        con.execute("INSERT INTO link VALUES(?,?,?,NULL)", (a, b, op))

    def target(r):
        return "ln2" if r == F(1, 3) else f"log({(1 + r) / (1 - r)})"

    parents = []
    for h, k, pair, w in reverse:
        r = F(1, k)
        for side, g in enumerate(pair):
            key = f"reverse:{h}:{k}:{side}"
            require(
                g["h"] == h and decode(g["argument"]) == (1 + r) / (1 - r),
                "reverse source",
            )
            add(
                key, target(r), "reverse", g, "reverse_log.json", "binomial_log", [g, w]
            )
            if (h, k) == (1, 3):
                base = ["96", "114"][side]
                require(
                    g == proofs[base]["proofs"]["binomial_log"]["goal"],
                    "catalog overlap",
                )
                link(key, "v7:" + base, "same_goal")
        if h <= 3 and k == 2 * h + 1:
            parents.append(f"reverse:{h}:{k}:0")

    def label(g):
        return f"{g['h']}:{g['shift']}:{decode(g['r'])}"

    for g in source["goals"]:
        key = "odd:" + label(g)
        add(
            key,
            target(decode(g["r"])) if decode(g["log"]) else "rational",
            "odd",
            g,
            "odd.json",
            "odd",
            [g, source["rule"]],
        )
        for p in parents:
            link(key, p, "rule_training")
    for i, (g, rule, w) in enumerate(good):
        key = "square:" + label(g)
        r = decode(g["r"])
        statement = dict(
            h=g["h"],
            shift=g["shift"],
            r=str(r),
            power=2,
            z=str(r * r * (1 - r * r) ** (2 * g["h"])),
            offset=w["offset"],
            log=w["log"],
        )
        add(
            key,
            target(r),
            "square",
            statement,
            f"squares.json.gz:{i + 1}",
            "second_primitive",
            [g, rule, w],
        )
        link(key, "odd:" + label(g), "integrates")
