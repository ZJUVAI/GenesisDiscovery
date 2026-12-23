"""Measure fallback coverage and rerun its proofs with one feature disabled."""

import argparse
import json
import os
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

MODES = ("exact", "ideal", "boxes", "roots", "scale", "multiplier",
         "newton", "split", "bridge", "transform", "repair")


def items(directory, audit):
    cases = json.loads(audit.read_text())["cases"]
    for path in sorted(directory.glob("suite*.jsonl")):
        if path.stem.endswith("_solution"):
            continue
        for line in path.read_text().splitlines():
            item = json.loads(line)
            key = path.stem + "/" + item["id"]
            if key in cases and item.get("task") == "prove":
                yield {"id": key, **{k: item[k] for k in
                                    ("variables", "assumptions", "goal", "task")}}


def measure(args):
    def run(pair):
        rows, mode = pair
        process = subprocess.run(
            [args.binary, "--planner-only"],
            input="".join(json.dumps(row) + "\n" for row in rows),
            text=True, stdout=subprocess.PIPE, check=True,
            env=dict(os.environ, V5_DISABLE=mode, RAYON_NUM_THREADS="1",
                     OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1"),
        )
        output = list(map(json.loads, process.stdout.splitlines()))
        if [r["id"] for r in rows] != [r["id"] for r in output]:
            raise ValueError("mismatched planner output")
        return output

    dataset = list(items(args.inputs, args.audit))
    if not dataset:
        raise ValueError("no matching proof tasks")
    with ThreadPoolExecutor(args.workers) as pool:
        chunks = [(dataset[i::args.workers], "") for i in range(args.workers)]
        baseline = sorted((r for part in pool.map(run, chunks) for r in part),
                          key=lambda r: r["id"])
        proved = {r["id"] for r in baseline if r["evidence"] == "proved"}
        gains = [r for r in dataset if r["id"] in proved]
        paths = Counter(",".join(r["stats"]["path"]) for r in baseline
                        if r["id"] in proved)
        report = {"items": len(dataset), "proved": len(proved), "paths": paths,
                  "without": {}, "proofs": sorted(proved)}
        for mode, results in zip(MODES, pool.map(run, [(gains, m) for m in MODES])):
            report["without"][mode] = [r["id"] for r in results
                                       if r["evidence"] != "proved"]
        return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path, help="baseline audit_unknown JSON")
    parser.add_argument("--inputs", type=Path, default=Path("benchmarks"))
    parser.add_argument("--binary", type=Path,
                        default=Path("target/release/examples/trace_search"))
    parser.add_argument("--workers", type=int, choices=range(1, 49), default=4)
    print(json.dumps(measure(parser.parse_args()), indent=2))
