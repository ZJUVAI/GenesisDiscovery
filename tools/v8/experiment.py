"""Offline evaluation. The Rust search receives no catalog, test points or labels."""

import hashlib
import json
import resource
import subprocess
import sys
import time
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path

import sympy as sp

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "tools/v7/auto_series/retained.jsonl"
SEARCH = ROOT / "target/release/v8"
CHECK = ROOT / "target/release/examples/v8_replay"
SHA = "274bceea35169a0df989796f6670e62f6e33ba42cf042f736f81bf53c356a3dd"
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
M = sp.Symbol("m")


def big(n):
    return [
        (n > 0) - (n < 0),
        [(abs(n) >> (32 * i)) % 2**32 for i in range((abs(n).bit_length() + 31) // 32)],
    ]


def rat(q):
    q = F(q)
    return [big(q.numerator), big(q.denominator)]


def decode(q):
    a, b = (s * sum(x << (32 * i) for i, x in enumerate(ds)) for s, ds in q)
    return F(a, b)


def poly(p):
    return {"coeffs": [rat(F(c)) for c in reversed(sp.Poly(p, M).all_coeffs())]}


def atoms(row):
    return [
        (i, c)
        for i, c in [
            (row[4], row[6]),
            (row[5], row[7]),
            *([row[12:]] if len(row) > 12 else []),
        ]
        if c
    ]


def normalize(row, *, angles=False, integer_domain=False):
    e, a, b, s, _, _, _, _, zero, name, p, q, *_ = row
    if any(7 <= i < 19 for i, _ in atoms(row)):
        return "harmonic"
    radicand = {"pi": 1, "pi/r2": 2, "pi/r3": 3}.get(name) if angles else None
    if name not in ("ln2", "ln3") and not radicand:
        return "other target"
    start = 0 if zero else 1

    def weight(n):
        w = 0
        for i, c in atoms(row):
            if i < 7:
                w += c * n ** (1 - i)
            else:
                h, j = SHIFTS[(i - 19) % 12]
                w += c / (h * n + j) ** (1 + (i - 19) // 12)
        return sp.cancel(w * sp.Rational(q, p) / n**s)

    def ratio(n):
        r = sp.Rational(a, b)
        for d, k in zip([2, 3, 4, 6], e):
            for c in [1] if d == 2 else [1, d - 1]:
                r *= ((d * n + c) / (d * n + d)) ** k
        return r

    n = M + start
    w = weight(n)
    first = w.subs(M, 0) * (ratio(sp.Integer(0)) if start else 1)
    # A cancelled zero in a term ratio could change the recurrence.
    wn, wd = sp.fraction(w)
    if integer_domain:
        if wn == 0 or any(
            root.is_integer and root >= 0
            for t in (wn, wd)
            for root in sp.Poly(t, M).ground_roots()
        ):
            return "integer zero"
    elif any(sp.Poly(t, M).count_roots(0, sp.oo) for t in (wn, wd)):
        return "weight sign"
    step = sp.cancel(ratio(n) * w.subs(M, M + 1) / w)
    return {
        "first": rat(first),
        "step": [poly(t) for t in sp.fraction(step)],
        "target": rat(radicand or int(name[2:])),
        **({"kind": "PiOverRoot"} if radicand else {}),
    }


def save(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True) + "\n")
    return path


def run_search(mode, inputs, dest):
    data = subprocess.check_output([SEARCH, mode], input=inputs.read_bytes())
    dest.write_bytes(data)
    return json.loads(data)


def family(out, kind):
    def observation(x):
        if kind == "odd":
            c, z, d, y = 2 * x, x * x, 2, (1 + x) / (1 - x)
        else:
            c, z, d, y = x, x, 1, 1 / (1 - x)
        return {
            "x": rat(x),
            "target": rat(y),
            "start": 0,
            "terms": [rat(c * z**i / (d * i + 1)) for i in range(5)],
        }

    train = [observation(x) for x in [F(1, 3), F(1, 2), F(2, 3), F(3, 4)]]
    src = save(out / (kind + ".train"), train)
    dest = out / (kind + ".law")
    law = run_search("fit", src, dest)
    # Freeze the complete law before creating test inputs.
    points = [F(0), F(-1, 2), F(4, 5), F(-1), F(1)]
    test = save(out / (kind + ".points"), list(map(rat, points)))
    values = json.loads(subprocess.check_output([CHECK, "family", test, dest]))
    assert len(values) == len(points) and values[-2:] == [None, None]
    for x, pair in zip(points[:-2], values[:-2], strict=True):
        center, error = map(decode, pair)
        expected = decode(observation(x)["target"])

        def at(poly, x=x):
            return sum(decode(c) * x**i for i, c in enumerate(poly["coeffs"]))

        assert at(law["target"][0]) / at(law["target"][1]) == expected
        # Independent reference. ln(y) via the odd expansion with 320 terms.
        t = (expected - 1) / (expected + 1)
        ref = sum(2 * t ** (2 * i + 1) / (2 * i + 1) for i in range(320))
        rem = 2 * abs(t) ** 641 / (641 * (1 - t * t))
        assert abs(ref - center) + rem <= error or (t == 0 and center == error == 0)
    save(out / (kind + ".predictions"), values)


def check_conversion(row, goal):
    """Compare the normalized step with the original binomial expressions."""
    e, a, b, s, _, _, _, _, zero, name, p, q, *_ = row
    assert decode(goal["target"]) == int(name[2:])
    term = decode(goal["first"])
    for m in range(32):
        n = m + int(not zero)
        cn = comb(2 * n, n)
        tn = comb(3 * n, n)
        factors = [
            F(cn, 4**n),
            F(tn * cn, 27**n),
            F(comb(4 * n, 2 * n) * cn, 64**n),
            F(comb(6 * n, 3 * n) * tn, 432**n),
        ]
        val = F(q, p) * F(a, b) ** n
        for f, k in zip(factors, e, strict=True):
            val *= f**k
        w = F(0)
        for i, c in atoms(row):
            if i < 7:
                w += c * F(n) ** (1 - i)
            else:
                h, j = SHIFTS[(i - 19) % 12]
                w += F(c, (h * n + j) ** (1 + (i - 19) // 12))
        assert val * w / n**s == term
        u, v = [
            sum(decode(x) * m**i for i, x in enumerate(t["coeffs"]))
            for t in goal["step"]
        ]
        term *= u / v


def check_groups(out, src):
    groups = run_search("groups", src, out / "groups.json")
    for idx, (law, keys) in enumerate(groups):
        path = save(out / f"group{idx}.law", law)
        subprocess.check_output([CHECK, "family", out / "odd.points", path])
        print("Catalog family", idx, keys)
    assert [law["d"] for law, _ in groups] == [1, 2]
    for i, kind in enumerate(("ordinary", "odd")):
        assert groups[i][0] == json.loads((out / (kind + ".law")).read_text())
    points = [rat(F(1, 5)), rat(F(2, 5)), rat(F(3, 7))]
    request = save(out / "expand-input.json", [[law for law, _ in groups], points])
    fresh = out / "fresh.json"
    goals = run_search("expand", request, fresh)
    assert len(goals) == 36
    witnesses = out / "fresh-proofs.json"
    run_search("search", fresh, witnesses)
    ids = json.loads(subprocess.check_output([CHECK, "search", fresh, witnesses]))
    print("Generated recurrences", len(goals), "replayed", len(ids))
    save(out / "fresh-ids.json", ids)


def combination(row):
    e, a, b, s, _, _, _, _, zero, name, p, q, *_ = row
    if any(e) or s or zero or name not in ("ln2", "ln3"):
        return None
    blocks = [[F(0) for _ in range(3)] for _ in range(2)]
    constant = F(0)
    for i, w in atoms(row):
        v = F(w * q, p)
        if i == 1:
            constant += v
        elif i in (2, 7, 19):
            blocks[0][(2, 7, 19).index(i)] += v
        elif i in (20, 21):
            blocks[1][0 if i == 20 else 2] += v
        elif i == 8:
            # Split H_(2n) into the even and odd denominators.
            blocks[0][1] += v / 2
            blocks[1][1] += v
        else:
            return None
    return {
        "z": rat(F(a, b)),
        "target": rat(int(name[2:])),
        "constant": rat(constant),
        "blocks": [list(map(rat, t)) for t in blocks],
    }


def compose(rows, out):
    goals = {str(r["id"]): g for r in rows if (g := combination(r["row"]))}
    laws = [
        json.loads((out / (name + ".law")).read_text()) for name in ("group0", "group1")
    ]
    src = save(out / "composition.json", goals)
    dest = out / "reuse.json"
    proofs = run_search("reuse", save(out / "reuse-input.json", [laws, goals]), dest)
    ids = json.loads(subprocess.check_output([CHECK, "reuse", src, dest, SOURCE]))
    assert set(ids) == {k for k, w in proofs.items() if w}
    print("Reuse", len(ids), "of", len(goals), sorted(map(int, ids)))
    return ids


def main(out):
    out.mkdir(exist_ok=True, parents=True)
    if not __debug__ or hashlib.sha256(SOURCE.read_bytes()).hexdigest() != SHA:
        raise ValueError("check the input digest and enable assertions")
    for kind in ("odd", "ordinary"):
        family(out, kind)
    rows = [json.loads(line) for line in SOURCE.read_text().splitlines()]
    assert [r["id"] for r in rows] == list(range(1, 156))
    goals = {}
    status = {}
    for r in rows:
        key = str(r["id"])
        goal = normalize(r["row"])
        if isinstance(goal, str):
            status[key] = goal
        else:
            check_conversion(r["row"], goal)
            goals[key] = goal
    src = save(out / "goals.json", goals)
    check_groups(out, src)
    dest = out / "proofs.json"
    start = time.monotonic()
    proofs = run_search("search", src, dest)
    elapsed = time.monotonic() - start
    ids = json.loads(subprocess.check_output([CHECK, "search", src, dest, SOURCE]))
    assert set(ids) == {k for k, w in proofs.items() if w}
    for k in goals:
        status[k] = "replayed" if k in ids else "no witness"
    extra = compose(rows, out)
    for key in extra:
        if key not in ids:
            status[key] = "reuse"
    assert len(status) == 155
    save(out / "coverage.json", status)
    print(Counter(status.values()), sorted(map(int, ids)), flush=True)
    print(
        "Search wall seconds",
        round(elapsed, 3),
        "peak child KiB",
        resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    )
    assert "135" in ids


if __name__ == "__main__":
    main(Path(sys.argv[1]))
