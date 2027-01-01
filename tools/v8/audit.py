"""Reject damaged proofs and claims in a separate process."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from experiment import CHECK, SOURCE, decode, rat, save


def audit(out, tmp):
    count = 0

    def reject(mode, goal, proof):
        nonlocal count
        a = save(tmp / "goal", goal)
        b = save(tmp / "proof", proof)
        r = subprocess.run([CHECK, mode, a, b], check=False, capture_output=True)
        if r.returncode != 1 or b"invalid" not in r.stderr:
            raise ValueError((mode, r.returncode, r.stderr))
        count += 1

    catalog = {
        str(v["id"]): v for v in map(json.loads, SOURCE.read_text().splitlines())
    }

    def read(name):
        return json.loads((out / name).read_text())

    for mode, src, dest in [
        ("search", "goals.json", "proofs.json"),
        ("reuse", "composition.json", "reuse.json"),
    ]:
        goals = read(src)
        for key, w in read(dest).items():
            if not w:
                continue
            s = goals[key]
            entry = json.loads(json.dumps(catalog[key]))
            entry["row"][6] += 1
            changed = save(tmp / "source", entry)
            a = save(tmp / "goal", {key: s})
            b = save(tmp / "proof", {key: w})
            r = subprocess.run(
                [CHECK, mode, a, b, changed], check=False, capture_output=True
            )
            if r.returncode != 1 or b"invalid catalog binding" not in r.stderr:
                raise ValueError((mode, key, r.stderr))
            count += 1
            reject(mode, {key: {**s, "target": rat(7)}}, {key: w})
            if mode == "search":
                reject(
                    mode, {key: {**s, "first": rat(decode(s["first"]) + 1)}}, {key: w}
                )
                reject(mode, {key: s}, {key: {**w, "radius": rat(1)}})
                w["weight"]["coeffs"][0] = rat(decode(w["weight"]["coeffs"][0]) + 1)
            else:
                reject(
                    mode,
                    {key: {**s, "constant": rat(decode(s["constant"]) + 1)}},
                    {key: w},
                )
                reject(mode, {key: s}, {key: {**w, "power": 0}})
                i = next(i for i, e in enumerate(w["exponents"]) if e)
                w["exponents"][i] += 1
            reject(mode, {key: s}, {key: w})
    for kind in ("ordinary", "odd"):
        law = read(kind + ".law")
        for patch in [
            {"start": 1},
            {"domain": [-1, 2]},
            {"d": 0},
            {"c": {"coeffs": [rat(1)]}},
        ]:
            reject("family", read(kind + ".points"), {**law, **patch})
    print("Rejected mutations", count)


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        audit(Path(sys.argv[1]), Path(folder))
