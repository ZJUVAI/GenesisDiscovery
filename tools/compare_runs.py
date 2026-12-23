"""Compare two complete bench suites runs by suite and item ID."""

import argparse
import json
from collections import Counter
from pathlib import Path


def read_run(directory):
    summary = json.loads((directory / "summary.json").read_text())
    rows = {}
    for suite in range(7):
        (path,) = directory.glob(f"suite{suite}_*_rows.jsonl")
        report = summary[str(suite)]
        evidence = Counter()
        for line in path.read_text().splitlines():
            row = json.loads(line)
            key = path.name.removesuffix("_rows.jsonl") + "/" + row["id"]
            if key in rows or row["false_proof"]:
                raise ValueError(f"duplicate or unsound row: {key}")
            rows[key] = row
            evidence[row["evidence"]] += 1
        if (report["items"] != sum(evidence.values())
                or report["evidence"] != evidence
                or report["replayed"] != evidence["proved"] + evidence["disproved"]
                or report["false_proofs"] or report["probe_failures"]):
            raise ValueError(f"inconsistent suite report: {path}")
    return rows


def compare(before, after):
    if before.keys() != after.keys():
        raise ValueError("item sets differ")
    gains, losses, conflicts = [], [], []
    events = Counter()
    for key in sorted(before):
        a, b = before[key], after[key]
        if a["task"] != b["task"]:
            raise ValueError(f"task changed: {key}")
        events.update(b.get("events", {}))
        if a["evidence"] == b["evidence"]:
            continue
        if a["evidence"] == "unknown":
            gains.append(key)
        elif b["evidence"] == "unknown":
            losses.append(key)
        else:
            conflicts.append(key)
    return {
        "items": len(before),
        "baseline": Counter(r["evidence"] for r in before.values()),
        "current": Counter(r["evidence"] for r in after.values()),
        "events": events,
        "unknown_reasons": Counter(r.get("reason") or "unspecified"
                                   for r in after.values() if r["evidence"] == "unknown"),
        "gains": gains, "losses": losses, "conflicts": conflicts,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    result = compare(read_run(args.before), read_run(args.after))
    print(json.dumps(result, indent=2))
    if result["losses"] or result["conflicts"]:
        raise SystemExit(1)
