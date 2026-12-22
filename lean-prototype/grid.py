import math
import statistics

from run import D, json, run, rust

data = []
for lang in ["rust", "lean"]:
    rec = list(map(json.loads, (D / f"{lang}-grid.jsonl").read_text().splitlines()))
    data.extend(x["values"] for x in rec)
    print(lang, statistics.median(x["ns"] for x in rec[1:]), flush=True)
assert all(v == data[0] for v in data)
pairs = [(a, b) for a in range(1, 17) for b in range(a, 17)]
assert data[0] == [math.isqrt(4 * a * b) for a, b in pairs]
samples = [
    {
        "id": f"{a}-{b}",
        "variables": ["x", "y"],
        "assumptions": [],
        "goal": f"{a}*x^2+{b}*y^2 >= {c}*x*y",
    }
    for (a, b), c in zip(pairs, data[0])
]
with open(D / "grid-rust.jsonl", "w") as out:
    for r, x in zip(samples, rust("sos", samples)):
        print(json.dumps(dict(id=r["id"], **x)), file=out)
run(
    "grid",
    [
        {"id": r["id"], "mode": 1, "p": e[0]}
        for r, e in zip(samples, rust("export", samples))
    ],
)
