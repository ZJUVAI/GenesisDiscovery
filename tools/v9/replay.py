"""Export or replay catalog evidence. Replay requires only Python and the Rust checker."""

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "tools/v7/auto_series/retained.jsonl"
DIGEST = "274bceea35169a0df989796f6670e62f6e33ba42cf042f736f81bf53c356a3dd"
CHECK = (
    Path(os.environ.get("CARGO_TARGET_DIR", ROOT / "target"))
    / "release/examples/v8_replay"
)
MODES = (
    "search",
    "square",
    "ladder",
    "binomial",
    "transport",
    "product",
    "reuse",
    "harmonic",
    "wz",
    "binomial_log",
    "dilog",
    "shifted_wz",
    "diagonal",
    "half_origin",
    "inverse_pi",
    "modular_series",
    "dougall",
)


def rows():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("catalog changed")
    return {str(row["id"]): row["level"] for row in map(json.loads, data.splitlines())}


def export(folder):
    data = {key: {"level": level, "proofs": {}} for key, level in rows().items()}

    def load(p):
        return json.loads(p.read_text())

    for mode in (*MODES, "squared-transfer"):
        base = folder
        if mode == "squared-transfer":
            base = folder / mode
            mode = "transport"
        goals = load(
            base / ("composition.json" if mode == "reuse" else f"{mode}.goals.json")
        )
        proofs = load(
            base / ("reuse.json" if mode == "reuse" else f"{mode}.proofs.json")
        )
        if goals.keys() != proofs.keys():
            raise ValueError("incomplete batch")
        links = {}
        if mode in ("product", "transport", "half_origin"):
            links = load(
                base / ("links.json" if mode == "transport" else f"{mode}.links.json")
            )
            if links.keys() != {k for k, v in proofs.items() if v}:
                raise ValueError("dependency mismatch")
        for k, w in proofs.items():
            if w is None:
                continue
            if mode in data[k]["proofs"]:
                raise ValueError("duplicate method")
            data[k]["level"] = "proved"
            data[k]["proofs"][mode] = {
                "goal": goals[k],
                "witness": w,
                "parent": links.get(k),
            }
    report = load(folder / "evidence.json")
    if report.keys() != data.keys():
        raise ValueError("missing rows")
    for k, row in data.items():
        parents = {v["parent"] for v in row["proofs"].values() if v["parent"]}
        if (
            report[k]["level"] != row["level"]
            or len(report[k]["methods"]) != len(row["proofs"])
            or parents != ({report[k]["parent"]} if report[k]["parent"] else set())
        ):
            raise ValueError("report mismatch")
    return data


def proof_records(data):
    """Index exact copies of a method, its normalized goal and its witness."""
    records = {}
    for key, row in data.items():
        for mode, entry in row["proofs"].items():
            signature = json.dumps(
                [mode, entry["goal"], entry["witness"]],
                sort_keys=True,
                separators=(",", ":"),
                allow_nan=False,
            )
            records.setdefault(signature, []).append(int(key))
    return sorted(sorted(keys) for keys in records.values())


def replay(data):
    original = rows()
    if original.keys() != data.keys():
        raise ValueError("missing rows")
    batches = {mode: {} for mode in MODES}
    for k, r in data.items():
        if r["level"] != ("proved" if r["proofs"] else original[k]):
            raise ValueError("unsupported evidence level")
        for mode, entry in r["proofs"].items():
            batches[mode][k] = entry
            if mode == "half_origin":
                w = entry["witness"]
                parent = (
                    data.get(entry["parent"], {}).get("proofs", {}).get("inverse_pi")
                )
                if not parent or (parent["goal"], parent["witness"]) != (
                    w["base"],
                    w["proof"],
                ):
                    raise ValueError("parent mismatch")
            elif mode in ("transport", "product"):
                w = entry["witness"]
                parent = data[entry["parent"]]["proofs"]
                source = w["proof"]
                method = "square" if "square" in source else "search"
                if parent[method]["goal"] != w["base"] or parent[method][
                    "witness"
                ] != source.get("square", source):
                    raise ValueError("parent mismatch")
            elif entry["parent"] is not None:
                raise ValueError("unexpected parent")
    accepted = set()
    total = 0
    with TemporaryDirectory() as tmp:
        for mode, batch in batches.items():
            files = []
            for key in ("goal", "witness"):
                path = Path(tmp) / key
                path.write_text(json.dumps({k: v[key] for k, v in batch.items()}))
                files.append(path)
            ids = json.loads(subprocess.check_output([CHECK, mode, *files, SOURCE]))
            if len(ids) != len(batch) or set(ids) != batch.keys():
                raise ValueError("replay mismatch")
            accepted.update(ids)
            total += len(ids)
    records = proof_records(data)
    print(
        total,
        "proof entries,",
        len(records),
        "distinct proof records,",
        len(accepted),
        "proved rows,",
        len(data) - len(accepted),
        "numeric row" if len(data) - len(accepted) == 1 else "numeric rows",
    )


if __name__ == "__main__":
    if len(sys.argv) == 3:
        bundle = export(Path(sys.argv[1]))
        replay(bundle)
        Path(sys.argv[2]).write_text(
            json.dumps(bundle, sort_keys=True, separators=(",", ":")) + "\n"
        )
    elif len(sys.argv) == 2:
        replay(json.loads(Path(sys.argv[1]).read_text()))
    else:
        raise SystemExit("usage: replay.py [catalog-directory] bundle.json")
