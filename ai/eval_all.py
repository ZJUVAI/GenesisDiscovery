"""Run a policy across Suites 0, 1, 2, 4, 5 and independently verify every solution via `bench replay`."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

SUITES = [
    ("suite0", "benchmarks/suite0_soundness.jsonl", ""),
    ("suite1", "benchmarks/suite1_algebraic.jsonl", "benchmarks/suite1_algebraic_solution.jsonl.gz"),
    ("suite2", "benchmarks/suite2_ineqmath.jsonl", "benchmarks/suite2_ineqmath_solution.jsonl.gz"),
    ("suite4", "benchmarks/suite4_olympiad.jsonl", "benchmarks/suite4_olympiad_solution.jsonl.gz"),
    ("suite5", "benchmarks/suite5_research.jsonl", "benchmarks/suite5_research_solution.jsonl.gz"),
]


def main() -> None:
    p = argparse.ArgumentParser()
    p.add_argument("--tag", required=True, help="Experiment tag, e.g. heuristic, qwen35_2b_base, qwen35_2b_sft")
    p.add_argument("--policy", choices=["heuristic", "vllm", "direct"], required=True)
    p.add_argument("--vllm-url", default="http://127.0.0.1:8000/v1")
    p.add_argument("--model", default="Qwen3.5-2B")
    p.add_argument("--use-base-solutions", action="store_true")
    p.add_argument("--minimal-leaf", action="store_true")
    p.add_argument("--no-counterexample", action="store_true")
    p.add_argument("--max-depth", type=int, default=2)
    p.add_argument("--num-candidates", type=int, default=8)
    p.add_argument("--repair-rounds", type=int, default=1)
    p.add_argument("--env-workers", type=int, default=16)
    p.add_argument("--concurrency", type=int, default=16)
    p.add_argument("--suites", default="suite0,suite1,suite2,suite4,suite5")
    p.add_argument("--out-dir", default="results/phase1")
    args = p.parse_args()

    out_dir = Path(args.out_dir) / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    selected = set(args.suites.split(","))
    bench_bin = str(Path(__file__).resolve().parent.parent / "target" / "release" / "bench")

    results = {}
    for key, suite_path, base_sol in SUITES:
        if key not in selected:
            continue
        sol_out = str(out_dir / f"{key}_solution.jsonl.gz")
        cmd = [
            sys.executable,
            "-m",
            "ai.search",
            "--suite",
            suite_path,
            "--policy",
            args.policy,
            "--vllm-url",
            args.vllm_url,
            "--model",
            args.model,
            "--out-solutions",
            sol_out,
            "--max-depth",
            str(args.max_depth),
            "--num-candidates",
            str(args.num_candidates),
            "--repair-rounds",
            str(args.repair_rounds),
            "--env-workers",
            str(args.env_workers),
            "--concurrency",
            str(args.concurrency),
        ]
        if args.use_base_solutions and base_sol:
            if args.minimal_leaf:
                min_sol = str(Path(args.out_dir) / "minimal_leaf_only" / Path(base_sol).name)
                cmd.extend(["--base-solutions", min_sol])
            else:
                cmd.extend(["--base-solutions", base_sol])
        if args.minimal_leaf:
            cmd.append("--minimal-leaf")
        if args.no_counterexample:
            cmd.append("--no-counterexample")

        print(f"=== Running {args.tag} on {key} ===", file=sys.stderr, flush=True)
        proc = subprocess.run(cmd, capture_output=True, text=True)
        if proc.stderr:
            sys.stderr.write(proc.stderr)
        if proc.returncode != 0:
            raise RuntimeError(f"eval failed on {key}: {proc.stderr}")
        summary = json.loads(proc.stdout)

        # Independent L0 replay audit via Rust `bench replay`
        replay_ok = True
        replay_msg = "empty"
        if os.path.exists(sol_out) and summary["proved"] > 0:
            rproc = subprocess.run(
                [bench_bin, "replay", sol_out],
                capture_output=True,
                text=True,
            )
            replay_ok = rproc.returncode == 0
            replay_msg = (rproc.stdout or rproc.stderr).strip()
            if not replay_ok:
                raise RuntimeError(f"L0 REPLAY FAILED on {sol_out}: {replay_msg}")

        summary["l0_replay_ok"] = replay_ok
        summary["l0_replay_msg"] = replay_msg
        results[key] = summary
        print(f"[{args.tag} | {key}] pass_rate={summary['pass_rate']}% proved={summary['proved']}/{summary['total']} newly_solved={summary['newly_solved']} false_proofs={summary['false_proofs']} replay={replay_msg}", flush=True)

    summary_path = out_dir / "summary.json"
    summary_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Saved summary -> {summary_path}", flush=True)


if __name__ == "__main__":
    main()
