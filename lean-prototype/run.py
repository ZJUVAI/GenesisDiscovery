"""Run from repository root. SOS_DIR points to the pinned leanprover/sos checkout."""

import concurrent.futures
import glob
import json
import os
import selectors
import subprocess as sp
import time
from pathlib import Path

D = Path("results/lean-pilot").resolve()
D.mkdir(exist_ok=True, parents=True)
BIN = "target/release/examples/lean_pilot"
SOS = Path(os.environ["SOS_DIR"]).resolve()
os.environ.update(OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", LEAN_NUM_THREADS="1")
env = dict(os.environ)
for line in sp.check_output(
    ["lake", "env", "printenv"], cwd=SOS, text=True
).splitlines():
    if line.startswith(("LEAN_PATH=", "LD_LIBRARY_PATH=", "PATH=")):
        k, v = line.split("=", 1)
        env[k] = v
lib = SOS / ".lake/packages/CSDP/.lake/build/lib"
cmd = [
    "lean",
    "-j1",
    *[
        "--load-dynlib=" + str(lib / x)
        for x in ("libcsdp.so", "libcsdp_bridge.so", "lean/CSDP_CSDP_Basic.so")
    ],
]


def rust(mode, rows):
    out = sp.check_output(
        [BIN, mode], input="".join(json.dumps(r) + "\n" for r in rows), text=True
    )
    ans = list(map(json.loads, out.splitlines()))
    assert len(ans) == len(rows)
    return ans


def rows():
    return [
        dict(r, suite=i)
        for i in (1, 4)
        for r in map(json.loads, open(glob.glob(f"benchmarks/suite{i}_*.jsonl")[0]))
    ]


def run(name, jobs, *, seconds=4, source=None):
    print(name, len(jobs), flush=True)
    base = source or Path("lean-prototype/Pilot.lean").read_text()
    (D / f"{name}.jobs").write_text(json.dumps(jobs, ensure_ascii=False))

    def batch(pair):
        label, chunk = pair
        f = D / f"{name}-{label}.lean"
        f.write_text(
            base + "".join(f"pilot {i} {j['mode']} : {j['p']}\n" for i, j in chunk)
        )
        start = time.perf_counter()
        got = {}
        active = None
        # Each completed command has its own clock. Kill a stuck native solver
        # and resubmit the rest of the file in a fresh Lean process.
        with (
            sp.Popen(
                cmd + [str(f)],
                cwd=SOS,
                env=env,
                stdout=sp.PIPE,
                stderr=sp.STDOUT,
                bufsize=0,
            ) as proc,
            selectors.DefaultSelector() as poller,
            f.with_suffix(".log").open("wb") as log,
        ):
            poller.register(proc.stdout, selectors.EVENT_READ)
            deadline = time.monotonic() + 45
            while True:
                if not poller.select(max(0, deadline - time.monotonic())):
                    proc.kill()
                    if active is not None:
                        got[active] = {
                            "status": "timeout",
                            "ns": seconds * 1_000_000_000,
                            "replay_ns": 0,
                        }
                    break
                buf = proc.stdout.readline()
                if not buf:
                    break
                log.write(buf)
                log.flush()
                if buf.startswith(b"START "):
                    active = int(buf.split()[1])
                    deadline = time.monotonic() + seconds
                if buf.startswith(b"RESULT "):
                    _, idx, status, ns, check = buf.decode().split()
                    got[int(idx)] = {
                        "status": status,
                        "ns": int(ns),
                        "replay_ns": int(check),
                    }
                    active = None
                    deadline = time.monotonic() + 45
        missing = [(i, j) for i, j in chunk if i not in got]
        if missing and len(chunk) > 1:
            n = len(missing) if got else max(1, len(missing) // 2)
            for k in range(0, len(missing), n):
                got.update(batch((f"{label}_{k}", missing[k : k + n])))
        elif missing:
            got[missing[0][0]] = {
                "status": "failed",
                "ns": int((time.perf_counter() - start) * 1e9),
                "replay_ns": 0,
            }
        return got

    items = list(enumerate(jobs))
    import random

    random.Random(17).shuffle(items)
    size = int(os.getenv("CHUNK", "40"))
    chunks = [(k, items[k : k + size]) for k in range(0, len(items), size)]
    with (
        open(D / f"{name}.jsonl", "w") as stream,
        concurrent.futures.ThreadPoolExecutor(int(os.getenv("WORKERS", "1"))) as pool,
    ):
        for fut in concurrent.futures.as_completed(
            [pool.submit(batch, c) for c in chunks]
        ):
            for i, r in fut.result().items():
                print(json.dumps({**jobs[i], **r}, ensure_ascii=False), file=stream)
            stream.flush()
