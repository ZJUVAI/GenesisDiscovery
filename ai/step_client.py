"""Python JSON-RPC client and worker pool for Rust `bench step-env`."""

from __future__ import annotations

import json
import os
import queue
import re
import subprocess
import threading
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

SYSTEM_PROMPT = (
    "You are an expert mathematical inequality prover operating over a minimal pure-L0 kernel.\n"
    "Given variables, assumptions, and a goal inequality, output exactly one JSON action object with no extra text:\n"
    '- {"type": "homogenize", "expr": "<optional equality constraint>"}\n'
    '- {"type": "substitute", "kind": "ravi" | "buffalo" | "rescale" | "sqrt_var" | "cbrt_var" | "even_power" | "prod_one_param" | "prod_one_poly" | "recip" | "linear_shift", ...}\n'
    '- {"type": "sum_bound", "kind": "tangent" | "cyclic_linear" | "reverse_amgm" | "denom_amgm" | "radical_linear" | "term_bound", "bound": "<optional cyclic single-term bound>"}\n'
    '- {"type": "prod_bound", "kind": "factor_amgm" | "univar_factor"}\n'
    '- {"type": "cauchy_holder", "kind": "titu" | "complement_titu" | "radical_cauchy" | "recip_radical_holder" | "recip_radical_cauchy", "weights": ["<optional per-term weights>"]}\n'
    '- {"type": "power_lift", "degree": 2 | 6}\n'
    '- {"type": "case_split", "expr": "<split expression E>"}\n'
    '- {"type": "insert_bridge", "expr": "<intermediate expression M>"}\n'
    '- {"type": "add_lemma", "lemma": "<auxiliary inequality>"}\n'
    '- {"type": "call_leaf_solver", "max_sos_degree": 6, "max_multistep_depth": 0}'
)

DEFAULT_BENCH_BIN = str(
    Path(__file__).resolve().parent.parent / "target" / "release" / "bench"
)


def format_problem_prompt(problem: dict[str, Any]) -> str:
    """Format a StepProblem dict into the canonical user prompt."""
    vars_str = ", ".join(problem.get("variables", []))
    assums = problem.get("assumptions", [])
    assums_str = "; ".join(assums) if assums else "none"
    goal_str = problem.get("goal", "")
    return f"Variables: {vars_str}\nAssumptions: {assums_str}\nGoal: {goal_str}"


def format_counterexample_feedback(
    ce: dict[str, str], refuted_subgoal_idx: int | None = None
) -> str:
    """Format an exact rational counterexample into a repair turn."""
    pts = ", ".join(f"{k}={v}" for k, v in sorted(ce.items()))
    idx_str = f"subgoal {refuted_subgoal_idx}" if refuted_subgoal_idx is not None else "goal"
    return (
        f"Refuted at {idx_str} with exact rational counterexample: {pts}.\n"
        "Propose a corrected JSON action."
    )


_JSON_OBJ_RE = re.compile(r"\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}", re.DOTALL)


def parse_action_json(text: str) -> dict[str, Any] | None:
    """Extract and validate a StepAction JSON object from model output."""
    if not text:
        return None
    # Strip <think>...</think> blocks if present (Qwen3/3.5/4 thinking mode).
    cleaned = re.sub(r"<think>.*?</think>", "", text, flags=re.DOTALL).strip()
    # Try direct JSON parse first.
    candidates = [cleaned]
    for m in _JSON_OBJ_RE.finditer(cleaned):
        candidates.append(m.group(0))
    for cand in candidates:
        try:
            obj = json.loads(cand)
        except json.JSONDecodeError:
            continue
        if not isinstance(obj, dict):
            continue
        atype = obj.get("type")
        if atype == "insert_bridge" and isinstance(obj.get("expr"), str) and obj["expr"].strip():
            return {"type": "insert_bridge", "expr": obj["expr"].strip()}
        if atype == "add_lemma" and isinstance(obj.get("lemma"), str) and obj["lemma"].strip():
            return {"type": "add_lemma", "lemma": obj["lemma"].strip()}
        if atype == "case_split" and isinstance(obj.get("expr"), str) and obj["expr"].strip():
            return {"type": "case_split", "expr": obj["expr"].strip()}
        if atype == "substitute" and obj.get("kind") in (
            "ravi",
            "buffalo",
            "rescale",
            "sqrt_var",
            "cbrt_var",
            "even_power",
            "prod_one_param",
            "prod_one_poly",
            "recip",
            "linear_shift",
        ):
            out: dict[str, Any] = {"type": "substitute", "kind": obj["kind"]}
            if isinstance(obj.get("order"), list):
                out["order"] = [str(x) for x in obj["order"]]
            if isinstance(obj.get("scales"), dict):
                out["scales"] = {str(k): str(v) for k, v in obj["scales"].items()}
            return out
        if atype == "homogenize":
            out_h: dict[str, Any] = {"type": "homogenize"}
            if isinstance(obj.get("expr"), str) and obj["expr"].strip():
                out_h["expr"] = obj["expr"].strip()
            return out_h
        if atype == "sum_bound" and obj.get("kind") in (
            "tangent",
            "cyclic_linear",
            "reverse_amgm",
            "denom_amgm",
            "radical_linear",
            "term_bound",
        ):
            out_sb: dict[str, Any] = {"type": "sum_bound", "kind": obj["kind"]}
            if isinstance(obj.get("bound"), str) and obj["bound"].strip():
                out_sb["bound"] = obj["bound"].strip()
            return out_sb
        if atype == "prod_bound" and obj.get("kind") in ("factor_amgm", "univar_factor"):
            return {"type": "prod_bound", "kind": obj["kind"]}
        if atype == "cauchy_holder" and obj.get("kind") in (
            "titu",
            "complement_titu",
            "radical_cauchy",
            "recip_radical_holder",
            "recip_radical_cauchy",
        ):
            out_ch: dict[str, Any] = {"type": "cauchy_holder", "kind": obj["kind"]}
            if isinstance(obj.get("weights"), list) and obj["weights"]:
                out_ch["weights"] = [str(w).strip() for w in obj["weights"] if str(w).strip()]
            return out_ch
        if atype == "power_lift":
            deg = int(obj.get("degree", 2))
            if deg in (2, 6):
                return {"type": "power_lift", "degree": deg}
        if atype == "call_leaf_solver":
            return {
                "type": "call_leaf_solver",
                "max_sos_degree": int(obj.get("max_sos_degree", 6)),
                "max_multistep_depth": int(obj.get("max_multistep_depth", 0)),
            }
    return None


@dataclass
class StepEnvClient:
    """Persistent stdio JSON-RPC client wrapping `bench step-env`."""

    bench_bin: str = DEFAULT_BENCH_BIN
    timeout_sec: float = 30.0

    def __post_init__(self) -> None:
        self._lock = threading.Lock()
        self._proc: subprocess.Popen[str] | None = None
        self._start()

    def _start(self) -> None:
        env = os.environ.copy()
        env["OMP_NUM_THREADS"] = "1"
        env["OPENBLAS_NUM_THREADS"] = "1"
        self._proc = subprocess.Popen(
            [self.bench_bin, "step-env"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            text=True,
            bufsize=1,
            env=env,
        )

    def close(self) -> None:
        with self._lock:
            if self._proc is not None:
                try:
                    if self._proc.stdin:
                        self._proc.stdin.close()
                    self._proc.terminate()
                    self._proc.wait(timeout=3)
                except Exception:
                    try:
                        self._proc.kill()
                    except Exception:
                        pass
                self._proc = None

    def _rpc(self, payload: dict[str, Any]) -> dict[str, Any]:
        with self._lock:
            if self._proc is None or self._proc.poll() is not None:
                self._start()
            assert self._proc is not None and self._proc.stdin and self._proc.stdout
            line = json.dumps(payload, separators=(",", ":")) + "\n"
            try:
                self._proc.stdin.write(line)
                self._proc.stdin.flush()
            except BrokenPipeError:
                self._start()
                assert self._proc is not None and self._proc.stdin and self._proc.stdout
                self._proc.stdin.write(line)
                self._proc.stdin.flush()

            result_box: list[str] = []

            def _read() -> None:
                assert self._proc is not None and self._proc.stdout
                result_box.append(self._proc.stdout.readline())

            t = threading.Thread(target=_read, daemon=True)
            t.start()
            t.join(self.timeout_sec)
            if t.is_alive() or not result_box or not result_box[0]:
                # Restart hung or crashed worker
                try:
                    self._proc.kill()
                except Exception:
                    pass
                self._proc = None
                return {
                    "ok": False,
                    "status": "invalid",
                    "error": "step_env timeout or EOF",
                    "elapsed_ms": int(self.timeout_sec * 1000),
                }
            return json.loads(result_box[0])

    def step(
        self,
        problem: dict[str, Any],
        action: dict[str, Any],
        check_counterexample: bool = True,
        try_fast_leaf: bool = True,
        ce_samples: int = 512,
        minimal_leaf: bool = False,
    ) -> dict[str, Any]:
        return self._rpc(
            {
                "cmd": "step",
                "problem": problem,
                "action": action,
                "check_counterexample": check_counterexample,
                "try_fast_leaf": try_fast_leaf,
                "ce_samples": ce_samples,
                "minimal_leaf": minimal_leaf,
            }
        )

    def compose(
        self,
        problem: dict[str, Any],
        action: dict[str, Any],
        child_certs: list[dict[str, Any]],
    ) -> dict[str, Any]:
        return self._rpc(
            {
                "cmd": "compose",
                "problem": problem,
                "action": action,
                "child_certs": child_certs,
            }
        )

    def verify(self, problem: dict[str, Any], cert: dict[str, Any]) -> dict[str, Any]:
        return self._rpc({"cmd": "verify", "problem": problem, "cert": cert})

    def bound_candidates(self, problem: dict[str, Any]) -> dict[str, Any]:
        return self._rpc({"cmd": "bound_candidates", "problem": problem})

    def check_constants_equal(self, a: str, b: str) -> bool:
        resp = self._rpc({"cmd": "check_constants_equal", "a": a, "b": b})
        return bool(resp.get("ok") and resp.get("status") == "equal")


class StepEnvPool:
    """Thread-safe pool of persistent `bench step-env` subprocesses."""

    def __init__(
        self,
        num_workers: int = 16,
        bench_bin: str = DEFAULT_BENCH_BIN,
        timeout_sec: float = 30.0,
    ) -> None:
        self.num_workers = max(1, min(num_workers, 48))
        self._pool: queue.Queue[StepEnvClient] = queue.Queue()
        self._clients: list[StepEnvClient] = []
        for _ in range(self.num_workers):
            c = StepEnvClient(bench_bin=bench_bin, timeout_sec=timeout_sec)
            self._clients.append(c)
            self._pool.put(c)
        self._executor = ThreadPoolExecutor(max_workers=self.num_workers)

    def step(
        self,
        problem: dict[str, Any],
        action: dict[str, Any],
        check_counterexample: bool = True,
        try_fast_leaf: bool = True,
        ce_samples: int = 512,
        minimal_leaf: bool = False,
    ) -> dict[str, Any]:
        c = self._pool.get()
        try:
            return c.step(
                problem,
                action,
                check_counterexample=check_counterexample,
                try_fast_leaf=try_fast_leaf,
                ce_samples=ce_samples,
                minimal_leaf=minimal_leaf,
            )
        finally:
            self._pool.put(c)

    def compose(
        self,
        problem: dict[str, Any],
        action: dict[str, Any],
        child_certs: list[dict[str, Any]],
    ) -> dict[str, Any]:
        c = self._pool.get()
        try:
            return c.compose(problem, action, child_certs)
        finally:
            self._pool.put(c)

    def verify(self, problem: dict[str, Any], cert: dict[str, Any]) -> dict[str, Any]:
        c = self._pool.get()
        try:
            return c.verify(problem, cert)
        finally:
            self._pool.put(c)

    def bound_candidates(self, problem: dict[str, Any]) -> dict[str, Any]:
        c = self._pool.get()
        try:
            return c.bound_candidates(problem)
        finally:
            self._pool.put(c)

    def check_constants_equal(self, a: str, b: str) -> bool:
        c = self._pool.get()
        try:
            return c.check_constants_equal(a, b)
        finally:
            self._pool.put(c)

    def map_steps(self, requests: list[tuple[dict[str, Any], dict[str, Any], bool, bool, int]]) -> list[dict[str, Any]]:
        futs = [
            self._executor.submit(self.step, p, a, ce, leaf, samples)
            for (p, a, ce, leaf, samples) in requests
        ]
        return [f.result() for f in futs]

    def close(self) -> None:
        self._executor.shutdown(wait=False)
        for c in self._clients:
            c.close()

    def __enter__(self) -> "StepEnvPool":
        return self

    def __exit__(self, *args: Any) -> None:
        self.close()
