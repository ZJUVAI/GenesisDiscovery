"""Run two release binaries on identical JSONL rows with independent deadlines."""

import argparse
import csv
import gzip
import hashlib
import json
import os
import random
import statistics
import subprocess
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(os.environ.get("SUITE_RESULTS", "results/v3"))
LIMIT = 20
WORKERS = 32
os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1")


def inputs():
    jobs = []
    for path in sorted(Path("benchmarks").glob("suite[0-6]_*.jsonl")):
        if path.stem.endswith("_solution"):
            continue
        jobs.extend(
            (path.stem, line) for line in path.read_text().splitlines() if line.strip()
        )
    random.Random(731).shuffle(jobs)
    return jobs


def solve(binary, job, seconds=LIMIT):
    suite, line = job
    item = json.loads(line)
    pcf = suite.startswith("suite3_")
    row = {
        "suite": suite,
        "id": item["id"],
        "task": item.get("task", "pcf"),
        "digest": hashlib.sha256(line.encode()).hexdigest(),
    }
    with TemporaryDirectory() as tmp:
        d = Path(tmp)
        src = d / (suite + ".jsonl")
        src.write_text(line + "\n")
        sol = d / (suite + "_solution.jsonl.gz")
        trace = d / "trace.jsonl"
        mode = (
            ["pcf-run", src, "--solutions", sol]
            if pcf
            else ["run", src, "--traces", trace, "--solutions-dir", d]
        )
        start = time.perf_counter()
        try:
            proc = subprocess.run(
                [binary, *mode, "--threads", "1"],
                check=False,
                capture_output=True,
                timeout=seconds,
            )
        except subprocess.TimeoutExpired:
            return dict(row, status="timeout", ms=seconds * 1000), None
        row["ms"] = round((time.perf_counter() - start) * 1000, 3)
        if proc.returncode:
            return dict(row, status="error", error=proc.stderr.decode()[:500]), None
        cert = ""
        if sol.exists():
            with gzip.open(sol, "rt") as stream:
                cert = stream.read().strip()
        result = json.loads(cert) if cert else {}
        if not pcf:
            result = json.loads(trace.read_text())
            assert not result["false_proof"]
        row.update(
            status=result.get("evidence", "unknown"),
            search_ms=result.get("elapsed_ms"),
            predicted=result.get("predicted"),
            reason=result.get("reason"),
        )
        assert bool(cert) == (row["status"] in ("proved", "disproved"))
        return row, cert


def run(binary, dest, *, retry=False):
    dest.mkdir(exist_ok=True, parents=True)
    jobs = inputs()
    seconds, workers = LIMIT, WORKERS
    if retry:
        base = binary.parent
        metadata = json.loads((base / "run.json").read_text())
        if metadata["binary"] != hashlib.sha256(binary.read_bytes()).hexdigest():
            raise ValueError("Executable differs from the timed run")
        selected = {
            r["digest"]
            for r in map(json.loads, (base / "rows.jsonl").read_text().splitlines())
            if r["status"] == "timeout"
        }
        jobs = [
            j for j in jobs if hashlib.sha256(j[1].encode()).hexdigest() in selected
        ]
        if len(jobs) != len(selected):
            raise ValueError("Input changed since the timed run")
        if not jobs:
            print("No timeouts to retry")
            return
        seconds, workers = 60, min(WORKERS, len(jobs))
    start = time.perf_counter()
    with (
        ThreadPoolExecutor(workers) as pool,
        (dest / "rows.jsonl").open("w") as rows,
        gzip.open(dest / "pcf.jsonl.gz", "wt") as pcf,
        gzip.open(dest / "proofs.jsonl.gz", "wt") as proofs,
    ):
        for row, cert in pool.map(lambda j: solve(binary, j, seconds), jobs):
            print(json.dumps(row), file=rows, flush=True)
            if cert:
                print(cert, file=pcf if row["task"] == "pcf" else proofs)
    elapsed = time.perf_counter() - start
    print("seconds", elapsed, flush=True)
    (dest / "run.json").write_text(
        json.dumps(
            {
                "seconds": elapsed,
                "workers": workers,
                "limit": seconds,
                "binary": hashlib.sha256(binary.read_bytes()).hexdigest(),
            }
        )
    )
    for command, name in [("replay", "proofs"), ("pcf-replay", "pcf")]:
        subprocess.run([binary, command, dest / (name + ".jsonl.gz")], check=True)


def report():
    def load(arm):
        rows = [
            json.loads(s) for s in (ROOT / arm / "rows.jsonl").read_text().splitlines()
        ]
        index = {(r["suite"], r["id"]): r for r in rows}
        assert len(rows) == len(index) == len(inputs())
        return index, json.loads((ROOT / arm / "run.json").read_text())

    a, m = load("before")
    b, n = load("after")
    assert a.keys() == b.keys()
    assert (m["limit"], m["workers"]) == (n["limit"], n["workers"])
    assert all(a[k]["digest"] == b[k]["digest"] for k in a)
    levels = ("proved", "disproved", "unknown", "timeout", "error")
    print("Wall seconds", m["seconds"], n["seconds"])
    rows = []
    for suite in sorted({k[0] for k in a}) + ["all"]:
        keys = [k for k in a if suite == "all" or k[0] == suite]
        for arm, data in [("before", a), ("after", b)]:
            counts = Counter(data[k]["status"] for k in keys)
            assert set(counts) <= set(levels)
            times = [data[k]["ms"] for k in keys]
            stats = [
                round(v, 2)
                for v in [
                    statistics.median(times),
                    statistics.quantiles(times, n=10, method="inclusive")[8],
                    sum(times) / 1000,
                ]
            ]
            rows.append([suite, arm, len(keys), *(counts[l] for l in levels), *stats])
            print(*rows[-1])
    with (ROOT / "summary.csv").open("w") as f:
        w = csv.writer(f)
        w.writerow(
            ["suite", "arm", "total", *levels, "median_ms", "p90_ms", "sum_seconds"]
        )
        w.writerows(rows)
    with (ROOT / "paired.csv").open("w") as f:
        w = csv.writer(f)
        w.writerow(
            [
                "suite",
                "id",
                "task",
                "before",
                "after",
                "before_ms",
                "after_ms",
                "old_answer",
                "new_answer",
            ]
        )
        for k in sorted(a):
            x, y = a[k], b[k]
            w.writerow(
                [
                    *k,
                    x["task"],
                    x["status"],
                    y["status"],
                    x["ms"],
                    y["ms"],
                    x.get("predicted"),
                    y.get("predicted"),
                ]
            )
    print(
        "Transitions",
        Counter(
            (a[k]["status"], b[k]["status"])
            for k in a
            if a[k]["status"] != b[k]["status"]
        ),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("arm", choices=["before", "after", "report", "retry"])
    args = parser.parse_args()
    if args.arm == "report":
        report()
    elif args.arm == "retry":
        run(ROOT / "after" / "bench", ROOT / "longer", retry=True)
    else:
        run(ROOT / args.arm / "bench", ROOT / args.arm)
