"""Match archived certificates to the input statements before mathematical replay."""

import argparse
import gzip
import json
from collections import Counter
from pathlib import Path

from compare_runs import read_run


def archive_profile(record, pcf):
    """Check the evidence container. Only the Rust verifier checks the mathematics."""
    fields = ("proof", "disproof", "proofs", "counterexamples", "partition")
    present = [name for name in fields if record.get(name) is not None]
    if len(present) != 1:
        raise ValueError(f"expected one evidence type: {record['id']}")
    kind = present[0]
    if kind in ("proofs", "counterexamples") and not record[kind]:
        raise ValueError(f"empty evidence: {record['id']}")
    if pcf:
        allowed = {("proof", "proved"): "pcf", ("disproof", "disproved"): "pcf"}
    else:
        allowed = {
            ("proofs", "proved"): "minimal_l0",
            ("counterexamples", "disproved"): "exact_counterexample",
            ("partition", "proved"): "real_closed_field",
            ("partition", "disproved"): "real_closed_field",
        }
    profile = allowed.get((kind, record["evidence"]))
    if profile is None:
        raise ValueError(f"wrong evidence type: {record['id']}")
    return profile


def audit(inputs, directory, profiles=False):
    rows = read_run(directory)
    summary = json.loads((directory / "summary.json").read_text()) if profiles else None
    totals = Counter()
    sources = set()
    archived = 0
    for index in range(7):
        (path,) = inputs.glob(f"suite{index}_*.jsonl")
        suite = path.stem
        pending = {}
        counts = Counter()
        with path.open() as stream:
            for line in stream:
                source = json.loads(line)
                key = suite + "/" + source["id"]
                row = rows[key]
                if key in sources or row["task"] != source.get("task", "pcf"):
                    raise ValueError(f"duplicate source or task mismatch: {key}")
                sources.add(key)
                if row["evidence"] in ("proved", "disproved"):
                    pending[key] = source
                elif profiles and row["kernel_profile"] is not None:
                    raise ValueError(f"profile without a certificate: {key}")
        fields = ("category", "goal") if index == 3 else (
            "variables", "assumptions", "task", "goal"
        )
        with gzip.open(directory / f"{suite}_solution.jsonl.gz", "rt") as stream:
            for line in stream:
                record = json.loads(line)
                key = suite + "/" + record["id"]
                source = pending.pop(key, None)
                if source is None or record["suite"] != suite:
                    raise ValueError(f"unexpected or duplicate certificate: {key}")
                if record["evidence"] != rows[key]["evidence"]:
                    raise ValueError(f"evidence mismatch: {key}")
                if profiles:
                    profile = archive_profile(record, index == 3)
                    if profile != rows[key]["kernel_profile"]:
                        raise ValueError(f"kernel profile mismatch: {key}")
                    counts[profile] += 1
                for field in fields:
                    if record[field] != source[field]:
                        raise ValueError(f"changed {field}: {key}")
                archived += 1
        if pending:
            raise ValueError(f"missing certificate: {next(iter(pending))}")
        if profiles and summary[str(index)]["kernel_profiles"] != counts:
            raise ValueError(f"kernel profile totals differ: {suite}")
        totals.update(counts)
    if sources != rows.keys():
        raise ValueError("input and result sets differ")
    result = {"sources": len(sources), "matched_certificates": archived}
    if profiles:
        result["kernel_profiles"] = totals
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--profiles", action="store_true",
                        help="check each kernel label and its suite total against the archive")
    args = parser.parse_args()
    print(json.dumps(audit(args.inputs, args.directory, args.profiles)))
