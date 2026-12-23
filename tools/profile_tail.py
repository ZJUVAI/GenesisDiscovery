"""Repeat the slowest real tasks of a suite run using one process per item.

Build with cargo build --release -p bench --bin bench --example trace_search.
The trace program handles fixed goals. Bound and relation tasks use bench run
to preserve their outer search. Keep the input ranking fixed across revisions.
"""

import argparse
import json
import os
import subprocess
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def select(args):
    ranked = []
    for file in sorted(args.run.glob("suite*_rows.jsonl")):
        suite = file.name.removesuffix("_rows.jsonl")
        for line in file.read_text().splitlines():
            row = json.loads(line)
            if row["task"] != "pcf":
                ranked.append((row["elapsed_ms"], suite, row["id"], row["task"]))
    selected = sorted(ranked, reverse=True)[:args.count]
    if not selected:
        raise ValueError("no real benchmark rows")
    sources = {}
    for suite in sorted({s for _, s, _, _ in selected}):
        for line in (args.inputs / f"{suite}.jsonl").read_text().splitlines():
            item = json.loads(line)
            key = (suite, item["id"])
            if key in sources:
                raise ValueError(f"duplicate source: {key}")
            sources[key] = item
    for rank, (elapsed, suite, key, task) in enumerate(selected, 1):
        item = sources[suite, key]
        if item["task"] != task:
            raise ValueError(f"task mismatch for {key}")
        yield rank, elapsed, suite, item


def profile(args, entry):
    rank, elapsed, suite, item = entry
    folder = args.out / f"{rank:03}"
    folder.mkdir(parents=True, exist_ok=True)
    source = folder / f"{suite}.jsonl"
    source.write_text(json.dumps(item) + "\n")
    env = dict(os.environ, OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1",
               RAYON_NUM_THREADS="1")
    start = time.monotonic()
    if item["task"] in ("relation", "bound"):
        path = folder / "outer.jsonl"
        subprocess.run([args.bench, "run", source, "--threads", "1", "--traces", path],
                       check=True, env=env, stdout=subprocess.DEVNULL)
        trace = json.loads(path.read_text())
        mode = "bench run"
    else:
        goal = {k: item[k] for k in ("id", "variables", "assumptions", "goal", "task")}
        process = subprocess.run([args.trace], text=True, input=json.dumps(goal) + "\n",
                                 stdout=subprocess.PIPE, check=True, env=env)
        trace = json.loads(process.stdout)
        mode = "trace_search"
    wall = round(1000 * (time.monotonic() - start))
    if trace["id"] != item["id"]:
        raise ValueError(f"trace ID mismatch for {item['id']}")
    attempts = trace.get("attempts", [])
    measured = sum(a["elapsed_us"] for a in attempts)
    top = sorted(attempts, key=lambda a: -a["elapsed_us"])[:3]
    result = dict(rank=rank, suite=suite, id=item["id"], task=item["task"],
                  mode=mode, original_ms=elapsed, wall_ms=wall,
                  attributed_ms=round(measured / 1000) if attempts else None,
                  evidence=trace["evidence"], reason=trace.get("reason"),
                  slowest=[(t["tactic"], round(t["elapsed_us"] / 1000)) for t in top])
    (folder / "trace.json").write_text(json.dumps(trace, indent=2) + "\n")
    print(json.dumps(result), flush=True)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--inputs", type=Path, default=Path("benchmarks"))
    parser.add_argument("--trace", type=Path, default=Path("target/release/examples/trace_search"))
    parser.add_argument("--bench", type=Path, default=Path("target/release/bench"))
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if not 1 <= args.jobs <= 48 or args.count < 1:
        parser.error("use 1 to 48 jobs and a positive count")
    entries = list(select(args))
    with ThreadPoolExecutor(args.jobs) as pool:
        reports = list(pool.map(lambda entry: profile(args, entry), entries))
    (args.out / "summary.json").write_text(json.dumps(reports, indent=2) + "\n")


if __name__ == "__main__":
    main()
