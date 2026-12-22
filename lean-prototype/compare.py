"""Fixed, source-stratified comparison. Run from the repository root."""

import csv
import json
import os
import random
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median

from run import BIN, D, env, run, rust

LIMIT = 15
ROOT = Path("lean-prototype")
os.environ.setdefault("CHUNK", "5")
os.environ.setdefault("WORKERS", "22")


def read(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def sample():
    # Reproduce both previous pilot selections without using solver results.
    def pool(i):
        return [
            dict(r, suite=i)
            for r in read(next(Path("benchmarks").glob(f"suite{i}_*.jsonl")))
            if r["task"] == "prove"
        ]

    four = pool(4)
    first = [r for r, e in zip(four, rust("export", four), strict=True) if e and e[1]][
        :20
    ]
    prev = first + random.Random(20261221).sample(
        [r for r in four if r not in first], 40
    )

    def key(r):
        return tuple(sorted("".join(h.split()) for h in r["assumptions"])), "".join(
            r["goal"].split()
        )

    seen = set(map(key, prev))
    rows = []
    for i in (2, 4, 5):
        src = pool(i)
        random.Random(20261222 + i).shuffle(src)
        keep = []
        for r in src:
            if key(r) not in seen:
                keep.append(r)
                seen.add(key(r))
            if len(keep) == 100:
                break
        assert len(keep) == 100
        rows += keep
    assert len({r["id"] for r in rows}) == len(rows)
    return rows


def baseline(r):
    try:
        out = subprocess.check_output(
            [BIN, "full"], input=json.dumps(r) + "\n", text=True, timeout=LIMIT
        )
        return dict(id=r["id"], **json.loads(out))
    except subprocess.TimeoutExpired:
        return {"id": r["id"], "status": "timeout", "ns": LIMIT * 10**9}


def main():
    rows = sample()
    if "rust" in sys.argv:
        with ThreadPoolExecutor(12) as pool, (D / "compare-rust.jsonl").open("w") as f:
            for x in pool.map(baseline, rows):
                print(json.dumps(x), file=f, flush=True)
    if "old" in sys.argv:
        jobs = [
            {"id": r["id"], "suite": r["suite"], "mode": 0, "p": e[0]}
            for r, e in zip(rows, rust("export", rows), strict=True)
            if e
        ]
        run("compare-old", jobs, seconds=LIMIT)

    if "new" in sys.argv:
        env["LEAN_PATH"] = str(D) + os.pathsep + env["LEAN_PATH"]
        old = (ROOT / "Pilot.lean").read_text()
        base = "import Genesis\n" + old[old.index("open Lean") :]
        base = (
            base[: base.index("    let tac ←")]
            + "    let tac ← `(tactic| genesis)\n"
            + base[base.index("    let g ← mkFreshExprMVar") :]
        )
        ext = rust("extended", rows)
        for x, y in zip(rust("export", rows), ext, strict=True):
            assert not x or x == y
        jobs = [
            {"id": r["id"], "suite": r["suite"], "mode": 0, "p": e[0]}
            for r, e in zip(rows, ext, strict=True)
            if e
        ]
        run("compare-new", jobs, seconds=LIMIT, source=base)

    if "report" in sys.argv:
        report(rows)


def report(rows):
    statuses = {}
    measurements = {}
    ids = {r["id"] for r in rows}
    for mode in ("rust", "old", "new"):
        data = read(D / f"compare-{mode}.jsonl")
        measurements[mode] = {r["id"]: r for r in data}
        results = {r["id"]: r["status"] for r in data}
        expected = (
            ids
            if mode == "rust"
            else {j["id"] for j in json.loads((D / f"compare-{mode}.jobs").read_text())}
        )
        assert (
            len(results) == len(data) and results.keys() == expected and expected <= ids
        )
        statuses[mode] = results
    joined = []
    for r in rows:
        answers = {m: s.get(r["id"], "unsupported") for m, s in statuses.items()}
        joined.append(
            dict(
                suite=r["suite"],
                id=r["id"],
                **answers,
                assumptions=json.dumps(r["assumptions"]),
                goal=r["goal"],
            )
        )
    with (D / "strategies.csv").open("w") as handle:
        writer = csv.DictWriter(handle, fieldnames=list(joined[0]))
        writer.writeheader()
        writer.writerows(joined)

    def solved(group, mode):
        return {r["id"] for r in group if r[mode] == "proved"}

    lines = [
        "# Proof search comparison",
        "",
        "Each solver had 15 seconds per problem. Unsupported inputs count as unsolved.",
        "",
        "| Suite | Total | Rust | Lean baseline | Lean enhanced | Both Rust and enhanced | Rust only | Enhanced only | Neither |",
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for i in (2, 4, 5, None):
        subset = [j for j in joined if not i or j["suite"] == i]
        a, b, c = (solved(subset, m) for m in statuses)
        lines.append(
            f"| {i or 'Total'} | {len(subset)} | {len(a)} | {len(b)} | {len(c)} | {len(a & c)} | {len(a - c)} | {len(c - a)} | {len(subset) - len(a | c)} |"
        )
    lines += [
        "",
        f"Enhanced Lean gained {len(c - b)} and lost {len(b - c)} against baseline Lean.",
        "",
        "| Method | Proved | Unknown | Timeout | Unsupported | Failed |",
        "|---|---:|---:|---:|---:|---:|",
    ]
    for m in statuses:
        counts = Counter(j[m] for j in joined)
        lines.append(
            "| "
            + m
            + " | "
            + " | ".join(
                str(counts[k])
                for k in ["proved", "unknown", "timeout", "unsupported", "failed"]
            )
            + " |"
        )
    lines += [
        "",
        f"Rust and enhanced Lean together covered {len(a | c)} problems in separate runs.",
        f"Of the {len(c - a)} additional cases, {len(c - a - b)} also defeated baseline Lean.",
        "",
        f"Median times on the {len(a & c)} shared successes, in milliseconds.",
        "Search includes internal checks. Replay is a separate check.",
        "",
        "| Method | Search | Replay |",
        "|---|---:|---:|",
    ]
    if a & c:
        for mode in ("rust", "new"):
            times = [measurements[mode][k] for k in a & c]
            search, replay = (
                median(t[field] for t in times) / 1e6 for field in ("ns", "replay_ns")
            )
            lines.append(f"| {mode} | {search:.3f} | {replay:.3f} |")
    with (D / "Replay.lean").open("w") as f:
        print("import Genesis\nset_option maxHeartbeats 220000", file=f)
        for i, r in enumerate(rows):
            key = r["id"]
            if key in c - a:
                p = measurements["new"][key]["p"]
                print(
                    f"-- {key}\ntheorem demo_{i} : {p} := by genesis\n#print axioms demo_{i}",
                    file=f,
                )
    lines += ["", "## Enhanced Lean successes outside the Rust result", ""]
    lines.extend(f"- `{key}`" for key in sorted(c - a))
    lines += ["", "## Regressions against baseline Lean", ""]
    lines.extend(f"- `{key}`" for key in sorted(b - c))
    (D / "strategies.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines[:18]))


if __name__ == "__main__":
    main()
