"""Check saved order experiments without importing or executing discovery."""

import json
import math
import os
import subprocess
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CHECK = (
    Path(os.environ.get("CARGO_TARGET_DIR", HERE.parents[1] / "target"))
    / "release/examples/v8_replay"
)


def decode(q):
    def integer(pair):
        sign, digits = pair
        return sign * sum(v << (32 * i) for i, v in enumerate(digits))

    return F(integer(q[0]), integer(q[1]))


def batch(mode, items):
    with TemporaryDirectory() as tmp:
        files = []
        for i in (0, 1):
            file = Path(tmp) / str(i)
            file.write_text(json.dumps({k: v[i] for k, v in items.items()}))
            files.append(file)
        ids = json.loads(subprocess.check_output([CHECK, mode, *files]))
        if sorted(ids) != sorted(items):
            raise ValueError("incomplete replay")


def coefficient(g, m):
    d = g["order"]
    result = F()
    for tags, c in g["weights"]:
        value = decode(c) / m**d
        for tag in tags:
            p = (tag - 1) % d + 1
            end = m if tag <= d else 2 * m
            value *= sum(F(m, i) ** p for i in range(1, end + 1))
        result += value
    return result


def shift_term(j, r, m):
    # Work directly at k=0. Divide truncated series by (1-h/i).
    def divide(s, i):
        v = s.copy()
        for k in range(1, len(s)):
            v[k] += v[k - 1] / i
        return v

    den = [F(1)] + [F()] * r
    for i in range(1, 2 * m):
        den = divide(den, i)
    prefix = [F(1)] + [F()] * j
    for i in range(1, m):
        for a in range(j, 0, -1):
            prefix[a] -= prefix[a - 1] / i**2
    y = divide(den, m)
    value = F()
    for a in range(j + 1):
        value += prefix[j - a] * (y[r] + divide(y, 2 * m)[r] / 2)
        if a < j:
            value += prefix[j - a - 1] * divide(divide(y, m), 2 * m)[r] / (2 * m * m)
            y = [v / (m * m) for v in divide(divide(y, m), m)]
    return value / math.comb(2 * j + 1 + r, r)


def split_term(d, m, family):
    values = [F(1)] + [F()] * d
    for i in range(1, m):
        for j in range(d, 0, -1):
            values[j] += family["slope"] * values[j - 1] / i
    total = family["constant"] * values[0]
    for j in range(1, d + 1):
        total = (
            family["constant"] * values[j]
            + (total + family["linear"] * values[j - 1]) / m
        )
    return total


def check(reports, law, shift):
    batch("harmonic_generator", {"law": [law["goal"], law["proof"]]})
    items = {}
    baseline = {}
    for policy in ("Full", "Strict", "Extend"):
        for d in (1, 2, 4, 5):
            outputs = reports[policy][str(d)]["outputs"]
            if len(outputs) != 2:
                raise ValueError("missing direction")
            for i, out in enumerate(outputs):
                if policy == "Strict" and d > 2:
                    if out != "Inconsistent":
                        raise ValueError("unexpected strict outcome")
                    continue
                g, w = out["Accepted"]
                if g["order"] != d or baseline.setdefault((d, i), g) != g:
                    raise ValueError("inconsistent degree")
                items[f"{policy}-{d}-{i}"] = (g, w)
    if len(law["direct_degree_three"]) != 2:
        raise ValueError("missing reference")
    for i, out in enumerate(law["direct_degree_three"]):
        g, w = out["Accepted"]
        if g["order"] != 3:
            raise ValueError("wrong reference")
        baseline[3, i] = g
        items[f"reference-3-{i}"] = (g, w)
    if [g["order"] for g, w in law["predictions"]] != [3, 4, 5]:
        raise ValueError("missing prediction")
    for g, w in law["predictions"]:
        d = g["order"]
        if g != baseline[d, 1]:
            raise ValueError("changed prediction")
        items[f"predict-{d}"] = (g, w)
    expected = {(j, d - 2 * j) for d in range(1, 6) for j in range(d // 2 + 1)}
    for j, r, g, w in shift["hits"]:
        d = 2 * j + r
        if (j, r) not in expected or g["order"] != d or (r < 2 and g != baseline[d, 0]):
            raise ValueError("changed shift")
        expected.remove((j, r))
        items[f"shift-{j}-{r}"] = (g, w)
    if expected:
        raise ValueError("missing shift")
    batch("harmonic_order", items)
    for m in range(1, 17):
        for j, r, g, _ in shift["hits"]:
            if coefficient(g, m) != shift_term(j, r, m):
                raise ValueError("shift coefficient mismatch")
        for d in range(1, 6):
            if coefficient(baseline[d, 1], m) != split_term(d, m, law["goal"]):
                raise ValueError("split coefficient mismatch")
    print(len(items), "saved witnesses, one parameter law, 256 finite checks")


if __name__ == "__main__":

    def load(name):
        return json.loads((HERE / f"order_{name}.json").read_text())

    check(load("transfer")["reports"], load("generator"), load("shift"))
