"""Compare solve rates on a fixed draw without filtering on either solver's success."""

import csv
import json
import os
import random
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

from run import BIN, D, rows, run, rust

pool = [r for r in rows() if r["suite"] == 4 and r["task"] == "prove"]
# The first pilot used the first 20 polynomial inequalities in file order.
excluded = [
    r["id"] for r, e in zip(pool, rust("export", pool), strict=True) if e and e[1]
][:20]
sample = random.Random(20261221).sample(
    [r for r in pool if r["id"] not in excluded], 40
)
jobs = [
    {"id": r["id"], "p": e[0], "mode": 0}
    for r, e in zip(sample, rust("export", sample), strict=True)
    if e
]


def baseline(r):
    try:
        out = subprocess.check_output(
            [BIN, "full"], input=json.dumps(r) + "\n", text=True, timeout=4
        )
        return json.loads(out)["status"]
    except subprocess.TimeoutExpired:
        return "timeout"


os.environ.update(WORKERS="10", CHUNK="2")
with ThreadPoolExecutor(10) as workers:
    results = [workers.submit(baseline, r) for r in sample]
    run("paired-rate", jobs)
lean = {
    r["id"]: r["status"]
    for r in map(json.loads, (D / "paired-rate.jsonl").read_text().splitlines())
}
assert len(lean) == len(jobs)
counts = Counter()
with (D / "paired-rate.csv").open("w") as stream:
    writer = csv.writer(stream)
    writer.writerow(["id", "expected", "rust", "lean", "goal"])
    for r, res in zip(sample, results, strict=True):
        a, b = res.result(), lean.get(r["id"], "unsupported")
        writer.writerow([r["id"], r["expected"], a, b, r["goal"]])
        counts[a, b] += 1
        if a != r["expected"] and b == r["expected"]:
            print("Lean only", r["id"], r["goal"])
print(counts)
