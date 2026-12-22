"""Aggregate by problem ID. Kernel replay medians use matched successes."""

import csv
import json
from pathlib import Path
from statistics import median

d = Path("results/lean-pilot")


def read(name):
    return list(map(json.loads, (d / f"{name}.jsonl").read_text().splitlines()))


def keyed(name):
    xs = read(name)
    out = {(r.get("suite", 0), r.get("mode", 1), r["id"]): r for r in xs}
    assert len(out) == len(xs)
    return out


with (d / "paired.csv").open("w") as out:
    w = csv.writer(out)
    w.writerow(
        [
            "suite",
            "mode",
            "id",
            "rust",
            "lean",
            "rust_search_ms",
            "lean_search_ms",
            "rust_replay_ms",
            "lean_kernel_ms",
        ]
    )
    for f, n in [("small", 60), ("grid", 136)]:
        r, l = keyed(f + "-rust"), keyed(f)
        assert len(r) == n and r.keys() == l.keys()
        for suite, mode in sorted({k[:2] for k in r}):
            keys = [k for k in r if k[:2] == (suite, mode)]
            ok = [k for k in keys if r[k]["status"] == l[k]["status"] == "proved"]
            for k in keys:
                assert r[k].get("p", l[k]["p"]) == l[k]["p"]
                w.writerow(
                    [
                        *k,
                        r[k]["status"],
                        l[k]["status"],
                        *[
                            a[k][metric] / 1e6 if a[k][metric] else ""
                            for metric in ["ns", "replay_ns"]
                            for a in (r, l)
                        ],
                    ]
                )
            print(f, suite, mode, len(keys), "shared", len(ok))
            for lang, a in [("rust", r), ("lean", l)]:
                print(
                    lang,
                    "proved",
                    sum(a[k]["status"] == "proved" for k in keys),
                    "median ms (search, paired search, paired check)",
                    *[
                        round(median(a[k][m] for k in ks) / 1e6, 4)
                        for m, ks in [("ns", keys), ("ns", ok), ("replay_ns", ok)]
                    ],
                )
                print(
                    [
                        (k[-1], a[k]["status"])
                        for k in keys
                        if a[k]["status"] != "proved"
                    ]
                )
for lang in ["rust", "lean"]:
    print(
        lang, "grid median ms", median(x["ns"] for x in read(lang + "-grid")[1:]) / 1e6
    )
