"""Write the row index and readable form of each recovered integral."""

import json
import sys
from pathlib import Path

from experiment import SOURCE, decode


def coeff(p):
    return ", ".join(str(decode(x)) for x in p["coeffs"])


def report(out):
    def load(name):
        return json.loads((out / name).read_text())

    status = load("coverage.json")
    moments = load("proofs.json")
    reuse = load("reuse.json")
    groups = load("groups.json")
    catalog = {
        str(r["id"]): r["row"][9]
        for r in map(json.loads, SOURCE.read_text().splitlines())
    }
    ids = [k for k in catalog if moments.get(k) or reuse.get(k)]
    assert set(ids) == {k for k, v in status.items() if v in ("replayed", "reuse")}
    print("# V8 replay results\n")
    print("The counts refer to the [frozen catalog](../v7/auto_series/CATALOG.md).")
    print("The [replay rules](README.md) state the mathematical assumptions.\n")
    print(
        f"**{len(ids)} of {len(status)} rows** passed independent replay. Each row counts once."
    )
    print("The two methods can give separate proofs of the same row.\n")
    print("## Parameter laws\n")
    print("Coefficients start at degree zero. The parameters satisfy -1 < x < 1.")
    print("Each law sums c(x) z(x)^m / (dm+1) for m from zero to infinity.")
    print("An integer multiplier k changes the input target ln(y) to ln(y^k).\n")
    print("| d | c | z | A | B | Target | Input rows × k |")
    print("|---|---|---|---|---|---|---|")
    for law, keys in groups:
        a, b = law["target"]
        rows = ", ".join(f"{key} × {power}" for key, power in keys)
        print(
            f"| {law['d']} | {coeff(law['c'])} | {coeff(law['z'])} | {coeff(a)} | {coeff(b)} | ln(A/B) | {rows} |"
        )
    print("\n## Catalog proofs\n")
    print("For a moment proof, the term with index m is the integral on [0,1] of")
    print("W(1−t^d) times [L t^(da) (1−t^d)^b]^m. The primitive after summation")
    print(
        "is ln(F/G)/k. Each polynomial column lists coefficients in ascending order.\n"
    )
    print("| Row | Target | Method | a,b,d | L | W | F | G | k |")
    print("|---|---|---|---|---|---|---|---|---|")
    for key in ids:
        w = moments.get(key)
        method = "reuse" if not w else ("both" if reuse.get(key) else "moment")
        cols = [""] * 6
        if w:
            cols = [
                ",".join(str(w[x]) for x in ("a", "b", "d")),
                str(decode(w["scale"])),
                coeff(w["weight"]),
                *map(coeff, w["primitive"]),
                str(w["power"]),
            ]
        print(f"| {key} | {catalog[key]} | {method} | " + " | ".join(cols) + " |")
    print("\n## Unresolved rows\n")
    print(
        "Each row has one reason. The harmonic filter runs before the target filter.\n"
    )
    for label in ["harmonic", "other target", "weight sign", "no witness"]:
        keys = [k for k in catalog if status[k] == label]
        print(f"- {label} ({len(keys)}) — " + ", ".join(keys))
    print("\n## Generated examples\n")
    print(
        f"{len(load('fresh-ids.json'))} of {len(load('fresh.json'))} generated recurrences passed."
    )
    print(
        "They are transformations of the two laws above. They do not enter the catalog count."
    )


if __name__ == "__main__":
    report(Path(sys.argv[1]))
