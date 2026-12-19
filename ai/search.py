"""Counterexample-pruned Best-First Search & evaluation harness over Rust `StepEnv`.

Supports all Phase-1 evaluation policies:
- `heuristic`: pure symbolic algebraic heuristic policy (no LLM)
- `vllm`: batched local vLLM policy with exact rational counterexample repair
- `direct`: single-shot LLM policy (no search tree, no repair)
"""

from __future__ import annotations

import argparse
import gzip
import json
import os
import re
import sys
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

from ai.step_client import (
    DEFAULT_BENCH_BIN,
    SYSTEM_PROMPT,
    StepEnvPool,
    format_counterexample_feedback,
    format_problem_prompt,
    parse_action_json,
)


def _load_jsonl_auto(path: str) -> list[dict[str, Any]]:
    opener = gzip.open if path.endswith(".gz") else open
    items: list[dict[str, Any]] = []
    with opener(path, "rt", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            items.append(json.loads(line))
    return items


def _save_jsonl_gz(path: str, records: list[dict[str, Any]]) -> None:
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    with gzip.open(path, "wt", encoding="utf-8") as f:
        for rec in records:
            f.write(json.dumps(rec, separators=(",", ":")) + "\n")


# ---------------------------------------------------------------------------
# Heuristic Policy (Baseline 2: Heuristic Search + StepEnv, zero LLM)
# ---------------------------------------------------------------------------

def _extract_innermost_abs(text: str) -> str | None:
    """Extract the argument of the innermost `abs(...)` call if present."""
    idx = text.find("abs(")
    if idx < 0:
        return None
    # Scan for the last `abs(` so nested `abs(...abs(E)...)` splits innermost first.
    idx = text.rfind("abs(")
    start = idx + 4
    depth = 1
    for pos in range(start, len(text)):
        ch = text[pos]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                inner = text[start:pos].strip()
                return inner if inner else None
    return None


def heuristic_candidates(problem: dict[str, Any]) -> list[dict[str, Any]]:
    """Generate structured algebraic candidate actions across the 8 StepEnv action families."""
    vs: list[str] = problem.get("variables", [])
    assums: list[str] = problem.get("assumptions", [])
    goal: str = problem.get("goal", "")
    all_text = " ; ".join(assums) + " |- " + goal
    cands: list[dict[str, Any]] = []
    n = len(vs)

    # 1. `abs(E)` elimination via CaseSplit
    abs_arg = _extract_innermost_abs(all_text)
    if abs_arg:
        cands.append({"type": "case_split", "expr": abs_arg})

    has_eq = any("=" in a and ">=" not in a and "<=" not in a and "!=" not in a for a in assums)
    prod_str = "*".join(vs) if vs else ""
    has_prod_one = bool(prod_str) and any(
        prod_str in a.replace(" ", "") and "=1" in a.replace(" ", "") for a in assums
    )
    has_recip_assump = any("/" in a and "=" in a and ">=" not in a and "<=" not in a for a in assums)
    has_sqrt = "sqrt(" in all_text
    has_cbrt = "^(1/3)" in all_text or "^(1 / 3)" in all_text
    has_frac = "/" in goal

    # 2. Triangle assumptions -> Ravi substitution
    if n == 3:
        a, b, c = vs[0], vs[1], vs[2]
        if any(f"{a}+{b}>{c}" in x.replace(" ", "") or f"{a}+{b}>={c}" in x.replace(" ", "") for x in assums):
            cands.append({"type": "substitute", "kind": "ravi"})

    # 3. Radical / root techniques
    if has_cbrt:
        if has_sqrt:
            cands.append({"type": "power_lift", "degree": 6})
        cands.append({"type": "substitute", "kind": "cbrt_var"})
        cands.append({"type": "sum_bound", "kind": "radical_linear"})

    if has_sqrt:
        if "/sqrt(" in goal.replace(" ", "") or "/(" in goal.replace(" ", ""):
            cands.append({"type": "cauchy_holder", "kind": "recip_radical_holder"})
            cands.append({"type": "cauchy_holder", "kind": "recip_radical_cauchy"})
        cands.append({"type": "cauchy_holder", "kind": "radical_cauchy"})
        cands.append({"type": "sum_bound", "kind": "radical_linear"})
        cands.append({"type": "substitute", "kind": "sqrt_var"})
        cands.append({"type": "power_lift", "degree": 2})

    # 4. Equality-constrained techniques (Tangent, Prod-One, Reciprocal, Homogenize)
    if has_eq:
        cands.append({"type": "sum_bound", "kind": "tangent"})
        if has_prod_one:
            cands.append({"type": "substitute", "kind": "prod_one_poly"})
            cands.append({"type": "substitute", "kind": "prod_one_param"})
        if has_recip_assump:
            cands.append({"type": "substitute", "kind": "recip"})
        cands.append({"type": "homogenize"})

    # 5. Rational / fraction techniques
    if has_frac and not has_sqrt:
        cands.append({"type": "cauchy_holder", "kind": "titu"})
        cands.append({"type": "cauchy_holder", "kind": "complement_titu"})
        cands.append({"type": "sum_bound", "kind": "cyclic_linear"})
        cands.append({"type": "sum_bound", "kind": "reverse_amgm"})
        cands.append({"type": "sum_bound", "kind": "denom_amgm"})
        if n == 3 and not has_eq:
            cands.append({"type": "cauchy_holder", "kind": "titu", "weights": [vs[0], vs[1], vs[2]]})

    # 6. Multiplicative factor bounds & algebraic degree reductions
    if "*" in goal and ("(" in goal):
        cands.append({"type": "prod_bound", "kind": "factor_amgm"})
        cands.append({"type": "prod_bound", "kind": "univar_factor"})

    if "^4" in goal or "^6" in goal or "^8" in goal:
        cands.append({"type": "substitute", "kind": "even_power"})

    if any((">=" in x or ">" in x or "<=" in x or "<" in x) and not x.replace(" ", "").endswith("0") for x in assums):
        cands.append({"type": "substitute", "kind": "linear_shift"})

    # 7. Buffalo Way, Pigeonhole / WLOG CaseSplit, and stronger pure-L0 SOS Leaf
    if n in (2, 3, 4) and not has_sqrt and not has_cbrt:
        cands.append({"type": "substitute", "kind": "buffalo"})

    if n == 3:
        a, b, c = vs[0], vs[1], vs[2]
        cands.extend(
            [
                {"type": "case_split", "expr": f"({a} - 1)*({b} - 1)"},
                {"type": "case_split", "expr": f"{a} - {b}"},
                {"type": "insert_bridge", "expr": f"({a} + {b} + {c})^2 / 3"},
                {"type": "insert_bridge", "expr": f"{a}*{b} + {b}*{c} + {c}*{a}"},
                {"type": "insert_bridge", "expr": f"3*{a}*{b}*{c}"},
            ]
        )
    elif n == 2:
        a, b = vs[0], vs[1]
        cands.extend(
            [
                {"type": "case_split", "expr": f"{a} - {b}"},
                {"type": "insert_bridge", "expr": f"2*{a}*{b}"},
                {"type": "insert_bridge", "expr": f"({a} + {b})^2 / 2"},
            ]
        )
    elif n >= 4:
        a, b = vs[0], vs[1]
        cands.append({"type": "case_split", "expr": f"{a} - {b}"})

    if not has_sqrt or n <= 4:
        sos_deg = 8 if n <= 3 else (6 if n == 4 else 4)
        cands.append({"type": "call_leaf_solver", "max_sos_degree": sos_deg, "max_multistep_depth": 1})
    return _dedup_actions(cands)


# ---------------------------------------------------------------------------
# vLLM OpenAI-Compatible Client
# ---------------------------------------------------------------------------

class VLLMClient:
    """Lightweight OpenAI-compatible client for local vLLM server."""

    def __init__(
        self,
        base_url: str,
        model: str,
        temperature: float = 0.7,
        max_tokens: int = 192,
        timeout: float = 60.0,
    ) -> None:
        self.url = base_url.rstrip("/") + "/chat/completions"
        self.model = model
        self.temperature = temperature
        self.max_tokens = max_tokens
        self.timeout = timeout

    def generate(
        self,
        messages: list[dict[str, str]],
        n: int = 1,
        temperature: float | None = None,
    ) -> list[str]:
        temp = self.temperature if temperature is None else temperature
        payload: dict[str, Any] = {
            "model": self.model,
            "messages": messages,
            "n": n,
            "temperature": temp if n > 1 else min(temp, 0.2),
            "max_tokens": self.max_tokens,
            "chat_template_kwargs": {"enable_thinking": False},
        }
        if n > 1:
            payload["top_p"] = 0.95
        data = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(
            self.url,
            data=data,
            headers={"Content-Type": "application/json"},
            method="POST",
        )
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                body = json.loads(resp.read().decode("utf-8"))
        except Exception:
            return []
        out: list[str] = []
        for choice in body.get("choices", []):
            msg = choice.get("message", {})
            content = msg.get("content") or ""
            out.append(content)
        return out


# ---------------------------------------------------------------------------
# Counterexample-Pruned AND-OR Best-First Search
# ---------------------------------------------------------------------------

def _split_relation_goal(goal: str) -> tuple[str, str] | None:
    """Split a relation goal on its top-level relation operator (`?`, `>=`, `<=`, `!=`, `>`, `<`, `=`)."""
    depth = 0
    i = 0
    n = len(goal)
    while i < n:
        ch = goal[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth = max(0, depth - 1)
        elif depth == 0:
            two = goal[i : i + 2]
            if two in (">=", "<=", "!="):
                return (goal[:i].strip(), goal[i + 2 :].strip())
            if ch in ("?", ">", "<", "="):
                return (goal[:i].strip(), goal[i + 1 :].strip())
        i += 1
    return None


def _dedup_actions(actions: list[dict[str, Any]]) -> list[dict[str, Any]]:
    seen: set[str] = set()
    out: list[dict[str, Any]] = []
    for a in actions:
        key = json.dumps(a, sort_keys=True)
        if key not in seen:
            seen.add(key)
            out.append(a)
    return out


def propose_actions(
    problem: dict[str, Any],
    policy: str,
    vllm: VLLMClient | None,
    num_candidates: int,
    temperature: float,
) -> list[dict[str, Any]]:
    if policy == "heuristic":
        cands = heuristic_candidates(problem)
        if len(cands) > num_candidates:
            leaf_act = next((a for a in cands if a.get("type") == "call_leaf_solver"), None)
            picked = cands[:num_candidates]
            if leaf_act is not None and all(a.get("type") != "call_leaf_solver" for a in picked):
                picked[-1] = leaf_act
            return picked
        return cands
    assert vllm is not None
    msgs = [
        {"role": "system", "content": SYSTEM_PROMPT},
        {"role": "user", "content": format_problem_prompt(problem)},
    ]
    raw_texts: list[str] = []
    if policy == "direct" or num_candidates <= 1:
        raw_texts.extend(vllm.generate(msgs, n=1, temperature=0.0))
    else:
        # 1 greedy + oversampled high-temperature candidates to prevent duplicate collapse
        raw_texts.extend(vllm.generate(msgs, n=1, temperature=0.0))
        sample_n = max(num_candidates * 2, 16)
        raw_texts.extend(
            vllm.generate(msgs, n=sample_n, temperature=max(temperature, 0.95))
        )
    parsed = [a for txt in raw_texts if (a := parse_action_json(txt)) is not None]
    return _dedup_actions(parsed)[:num_candidates]


def solve_problem_search(
    problem: dict[str, Any],
    env: StepEnvPool,
    policy: str,
    vllm: VLLMClient | None,
    max_depth: int = 2,
    num_candidates: int = 8,
    repair_rounds: int = 1,
    temperature: float = 0.7,
    no_counterexample: bool = False,
    try_fast_leaf: bool = True,
    ce_samples: int = 512,
    minimal_leaf: bool = False,
) -> tuple[str, dict[str, Any] | None, dict[str, Any] | None]:
    """Search for a pure-L0 ProofCert for `problem`.

    Returns `(status, cert, counterexample)` where status is `"proved"`, `"disproved"`, or `"unknown"`.
    """
    candidates = propose_actions(problem, policy, vllm, num_candidates, temperature)
    if not candidates:
        return ("unknown", None, None)

    check_ce = not no_counterexample
    pending_subgoals: list[tuple[dict[str, Any], dict[str, Any]]] = []

    for act in candidates:
        resp = env.step(
            problem,
            act,
            check_counterexample=check_ce,
            try_fast_leaf=try_fast_leaf,
            ce_samples=ce_samples,
            minimal_leaf=minimal_leaf,
        )
        st = resp.get("status", "invalid")
        if st == "solved" and resp.get("cert") is not None:
            return ("proved", resp["cert"], None)

        if st == "refuted":
            # Only treat as root `disproved` when StepEnv refuted the root problem itself
            # (`refuted_subgoal_idx is None`), never when an intermediate subgoal was refuted!
            if resp.get("refuted_subgoal_idx") is None and resp.get("counterexample"):
                return ("disproved", None, resp["counterexample"])

            # Counterexample-guided repair turn for LLM policies
            if (
                policy == "vllm"
                and vllm is not None
                and not no_counterexample
                and repair_rounds > 0
                and resp.get("counterexample")
            ):
                cur_act = act
                cur_resp = resp
                for _ in range(repair_rounds):
                    ce = cur_resp.get("counterexample")
                    if not ce:
                        break
                    repair_msgs = [
                        {"role": "system", "content": SYSTEM_PROMPT},
                        {"role": "user", "content": format_problem_prompt(problem)},
                        {"role": "assistant", "content": json.dumps(cur_act, separators=(",", ":"))},
                        {
                            "role": "user",
                            "content": format_counterexample_feedback(
                                ce, cur_resp.get("refuted_subgoal_idx")
                            ),
                        },
                    ]
                    rep_texts = vllm.generate(repair_msgs, n=1, temperature=0.2)
                    rep_act = parse_action_json(rep_texts[0]) if rep_texts else None
                    if rep_act is None:
                        break
                    cur_act = rep_act
                    cur_resp = env.step(
                        problem,
                        cur_act,
                        check_counterexample=True,
                        try_fast_leaf=try_fast_leaf,
                        ce_samples=ce_samples,
                        minimal_leaf=minimal_leaf,
                    )
                    if cur_resp.get("status") == "solved" and cur_resp.get("cert") is not None:
                        return ("proved", cur_resp["cert"], None)
                    if cur_resp.get("status") == "subgoals":
                        pending_subgoals.append((cur_act, cur_resp))
                        break
                    if cur_resp.get("status") != "refuted":
                        break
            continue

        if st == "subgoals" and resp.get("subgoals"):
            if act.get("type") == "call_leaf_solver":
                continue
            sgs = resp["subgoals"]
            if len(sgs) == 1 and sgs[0].get("goal") == problem.get("goal") and sgs[0].get("assumptions") == problem.get("assumptions"):
                continue
            pending_subgoals.append((act, resp))

    # Depth > 1: expand the most promising open subgoal decomposition (prioritize fewest unsolved subgoals)
    if max_depth > 1 and pending_subgoals:
        pending_subgoals.sort(
            key=lambda pair: sum(1 for ok in pair[1].get("subgoal_solved", []) if not ok)
        )
        for act, resp in pending_subgoals[:3]:
            subgoals = resp.get("subgoals", [])
            solved_flags = resp.get("subgoal_solved", [])
            certs: list[dict[str, Any] | None] = list(resp.get("subgoal_certs", []))
            if len(certs) != len(subgoals):
                continue
            all_ok = True
            for i, sp in enumerate(subgoals):
                if solved_flags[i] and certs[i] is not None:
                    continue
                st_sub, cert_sub, _ = solve_problem_search(
                    sp,
                    env,
                    policy=policy,
                    vllm=vllm,
                    max_depth=max_depth - 1,
                    num_candidates=max(2, num_candidates // 2),
                    repair_rounds=repair_rounds,
                    temperature=temperature,
                    no_counterexample=no_counterexample,
                    try_fast_leaf=try_fast_leaf,
                    ce_samples=ce_samples,
                    minimal_leaf=minimal_leaf,
                )
                if st_sub == "proved" and cert_sub is not None:
                    certs[i] = cert_sub
                else:
                    all_ok = False
                    break
            if all_ok and all(c is not None for c in certs):
                comp = env.compose(problem, act, [c for c in certs if c is not None])
                if comp.get("status") == "solved" and comp.get("cert") is not None:
                    return ("proved", comp["cert"], None)

    return ("unknown", None, None)


def evaluate_suite(args: argparse.Namespace) -> dict[str, Any]:
    items = _load_jsonl_auto(args.suite)
    suite_name = Path(args.suite).stem

    # Optional carry-over of already L0-verified solutions (never used for `direct` or `suite0`).
    base_sols: dict[str, dict[str, Any]] = {}
    if args.base_solutions and os.path.exists(args.base_solutions):
        for rec in _load_jsonl_auto(args.base_solutions):
            base_sols[rec["id"]] = rec

    vllm = (
        VLLMClient(
            base_url=args.vllm_url,
            model=args.model,
            temperature=args.temperature,
            max_tokens=args.max_tokens,
        )
        if args.policy in ("vllm", "direct")
        else None
    )

    is_soundness_suite = "suite0" in suite_name
    max_depth = 1 if args.policy == "direct" else args.max_depth
    num_cands = 1 if args.policy == "direct" else args.num_candidates
    rep_rounds = 0 if (args.policy == "direct" or args.no_counterexample) else args.repair_rounds

    solutions: list[dict[str, Any]] = []
    proved = 0
    disproved = 0
    unknown = 0
    false_proofs = 0
    newly_solved = 0
    total_ms = 0.0

    # Separate carried-over vs items to search
    to_search: list[dict[str, Any]] = []
    for it in items:
        if not is_soundness_suite and it["id"] in base_sols:
            rec = base_sols[it["id"]]
            solutions.append(rec)
            if rec.get("evidence") == "proved":
                proved += 1
            elif rec.get("evidence") == "disproved":
                disproved += 1
        else:
            to_search.append(it)

    if args.limit and args.limit > 0:
        to_search = to_search[: args.limit]

    def _run_one(item: dict[str, Any], pool: StepEnvPool) -> tuple[dict[str, Any], str, dict[str, Any] | None, float]:
        t0 = time.perf_counter()
        task = item.get("task", "prove")
        prob = {
            "variables": item.get("variables", []),
            "assumptions": item.get("assumptions", []),
            "goal": item.get("goal", ""),
        }

        if task == "bound":
            b_resp = pool.bound_candidates(prob)
            c_list = b_resp.get("bound_constants", [])
            sub_list = b_resp.get("subgoals", [])
            for c_str, inst_prob in zip(c_list, sub_list):
                st, cert, _ = solve_problem_search(
                    inst_prob,
                    pool,
                    policy=args.policy,
                    vllm=vllm,
                    max_depth=max_depth,
                    num_candidates=num_cands,
                    repair_rounds=rep_rounds,
                    temperature=args.temperature,
                    no_counterexample=args.no_counterexample,
                    try_fast_leaf=True,
                    ce_samples=args.ce_samples,
                    minimal_leaf=args.minimal_leaf,
                )
                if st == "proved" and cert is not None:
                    rec = {
                        "id": item["id"],
                        "suite": suite_name,
                        "task": task,
                        "variables": item["variables"],
                        "assumptions": item["assumptions"],
                        "goal": item["goal"],
                        "evidence": "proved",
                        "predicted": c_str,
                        "proofs": [cert],
                        "elapsed_ms": int((time.perf_counter() - t0) * 1000.0),
                    }
                    return (item, f"bound:{c_str}", rec, (time.perf_counter() - t0) * 1000.0)
            return (item, "unknown", None, (time.perf_counter() - t0) * 1000.0)

        if task == "relation":
            parts = _split_relation_goal(prob["goal"])
            if parts is None:
                return (item, "unknown", None, (time.perf_counter() - t0) * 1000.0)
            lhs_str, rhs_str = parts
            # 1. Test equality `=` first via fast leaf (refutes non-equalities in ~1 ms),
            #    then `>=` (with strict `>` upgrade), then `<=` (with strict `<` upgrade)!
            eq_prob = dict(prob)
            eq_prob["goal"] = f"{lhs_str} = {rhs_str}"
            eq_resp = pool.step(
                eq_prob,
                {"type": "call_leaf_solver", "max_sos_degree": 4, "max_multistep_depth": 0},
                check_counterexample=not args.no_counterexample,
                try_fast_leaf=True,
                ce_samples=args.ce_samples,
                minimal_leaf=args.minimal_leaf,
            )
            if eq_resp.get("status") == "solved" and eq_resp.get("cert") is not None:
                rec = {
                    "id": item["id"],
                    "suite": suite_name,
                    "task": task,
                    "variables": item["variables"],
                    "assumptions": item["assumptions"],
                    "goal": item["goal"],
                    "evidence": "proved",
                    "predicted": "=",
                    "proofs": [eq_resp["cert"]],
                    "elapsed_ms": int((time.perf_counter() - t0) * 1000.0),
                }
                return (item, "rel:=", rec, (time.perf_counter() - t0) * 1000.0)

            for weak_op, strict_op in ((">=", ">"), ("<=", "<")):
                cand_prob = dict(prob)
                cand_prob["goal"] = f"{lhs_str} {weak_op} {rhs_str}"
                # Quick 1 ms root check before full multi-step search: either solves directly or refutes wrong direction!
                probe = pool.step(
                    cand_prob,
                    {"type": "call_leaf_solver", "max_sos_degree": 4, "max_multistep_depth": 0},
                    check_counterexample=not args.no_counterexample,
                    try_fast_leaf=True,
                    ce_samples=args.ce_samples,
                    minimal_leaf=args.minimal_leaf,
                )
                if probe.get("status") == "refuted" and probe.get("refuted_subgoal_idx") is None:
                    continue
                if probe.get("status") == "solved" and probe.get("cert") is not None:
                    st, cert = "proved", probe["cert"]
                else:
                    st, cert, _ = solve_problem_search(
                        cand_prob,
                        pool,
                        policy=args.policy,
                        vllm=vllm,
                        max_depth=max_depth,
                        num_candidates=num_cands,
                        repair_rounds=rep_rounds,
                        temperature=args.temperature,
                        no_counterexample=args.no_counterexample,
                        try_fast_leaf=True,
                        ce_samples=args.ce_samples,
                        minimal_leaf=args.minimal_leaf,
                    )
                if st == "proved" and cert is not None:
                    chosen_op = weak_op
                    chosen_cert = cert
                    # Try upgrading to strict `>` / `<` if no counterexample refutes strictness!
                    strict_prob = dict(prob)
                    strict_prob["goal"] = f"{lhs_str} {strict_op} {rhs_str}"
                    s_probe = pool.step(
                        strict_prob,
                        {"type": "call_leaf_solver", "max_sos_degree": 4, "max_multistep_depth": 0},
                        check_counterexample=True,
                        try_fast_leaf=True,
                        ce_samples=args.ce_samples,
                        minimal_leaf=args.minimal_leaf,
                    )
                    if s_probe.get("status") == "solved" and s_probe.get("cert") is not None:
                        chosen_op = strict_op
                        chosen_cert = s_probe["cert"]
                    elif not (s_probe.get("status") == "refuted" and s_probe.get("refuted_subgoal_idx") is None):
                        st_s, cert_s, _ = solve_problem_search(
                            strict_prob,
                            pool,
                            policy=args.policy,
                            vllm=vllm,
                            max_depth=max_depth,
                            num_candidates=num_cands,
                            repair_rounds=rep_rounds,
                            temperature=args.temperature,
                            no_counterexample=False,
                            try_fast_leaf=True,
                            ce_samples=args.ce_samples,
                            minimal_leaf=args.minimal_leaf,
                        )
                        if st_s == "proved" and cert_s is not None:
                            chosen_op = strict_op
                            chosen_cert = cert_s
                    rec = {
                        "id": item["id"],
                        "suite": suite_name,
                        "task": task,
                        "variables": item["variables"],
                        "assumptions": item["assumptions"],
                        "goal": item["goal"],
                        "evidence": "proved",
                        "predicted": chosen_op,
                        "proofs": [chosen_cert],
                        "elapsed_ms": int((time.perf_counter() - t0) * 1000.0),
                    }
                    return (item, f"rel:{chosen_op}", rec, (time.perf_counter() - t0) * 1000.0)
            return (item, "unknown", None, (time.perf_counter() - t0) * 1000.0)

        # `prove`, `equiv`, `disprove`
        st, cert, ce = solve_problem_search(
            prob,
            pool,
            policy=args.policy,
            vllm=vllm,
            max_depth=max_depth,
            num_candidates=num_cands,
            repair_rounds=rep_rounds,
            temperature=args.temperature,
            no_counterexample=args.no_counterexample,
            try_fast_leaf=True,
            ce_samples=args.ce_samples,
            minimal_leaf=args.minimal_leaf,
        )
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        if st == "proved" and cert is not None:
            rec = {
                "id": item["id"],
                "suite": suite_name,
                "task": task,
                "variables": item["variables"],
                "assumptions": item["assumptions"],
                "goal": item["goal"],
                "evidence": "proved",
                "predicted": "proved",
                "proofs": [cert],
                "elapsed_ms": int(elapsed_ms),
            }
            return (item, "proved", rec, elapsed_ms)
        if st == "disproved" and ce is not None:
            return (item, "disproved", None, elapsed_ms)
        return (item, "unknown", None, elapsed_ms)

    with StepEnvPool(
        num_workers=args.env_workers,
        bench_bin=args.bench_bin,
        timeout_sec=args.step_timeout,
    ) as pool:
        with ThreadPoolExecutor(max_workers=args.concurrency) as ex:
            futs = [ex.submit(_run_one, it, pool) for it in to_search]
            done_cnt = 0
            for fut in as_completed(futs):
                item, status, rec, ms = fut.result()
                total_ms += ms
                done_cnt += 1
                expected = item.get("expected", "proved")
                if status == "proved" and rec is not None:
                    if expected in ("disproved", "unknown_or_disproved"):
                        false_proofs += 1
                    else:
                        proved += 1
                        newly_solved += 1
                        solutions.append(rec)
                elif status.startswith("bound:") and rec is not None:
                    c_pred = status.split(":", 1)[1]
                    if pool.check_constants_equal(c_pred, expected):
                        proved += 1
                        newly_solved += 1
                        solutions.append(rec)
                    else:
                        # Valid L0 bound differing from dataset label (same rule as bench runner.rs)
                        unknown += 1
                elif status.startswith("rel:") and rec is not None:
                    op = status.split(":", 1)[1]
                    if op == expected:
                        proved += 1
                        newly_solved += 1
                        solutions.append(rec)
                    elif (op, expected) in ((">=", ">"), ("<=", "<"), (">", ">="), ("<", "<=")):
                        # Valid weaker or stricter L0-verified proof (same rule as bench runner.rs)
                        unknown += 1
                    else:
                        false_proofs += 1
                elif status == "disproved":
                    if expected in ("disproved", "unknown_or_disproved"):
                        disproved += 1
                    else:
                        unknown += 1
                else:
                    unknown += 1

                if done_cnt % 50 == 0 or done_cnt == len(to_search):
                    print(
                        f"[{suite_name} | {args.policy}] {done_cnt}/{len(to_search)} searched | "
                        f"total_proved={proved} newly_solved={newly_solved} disproved={disproved} "
                        f"false_proofs={false_proofs}",
                        file=sys.stderr,
                        flush=True,
                    )

    if args.out_solutions:
        solutions.sort(key=lambda r: r["id"])
        _save_jsonl_gz(args.out_solutions, solutions)

    total = len(items)
    solved_total = disproved if is_soundness_suite else proved
    summary = {
        "suite": suite_name,
        "policy": args.policy,
        "model": args.model,
        "no_counterexample": args.no_counterexample,
        "total": total,
        "searched": len(to_search),
        "proved": proved,
        "disproved": disproved,
        "unknown": unknown,
        "newly_solved": newly_solved,
        "false_proofs": false_proofs,
        "pass_rate": round(100.0 * solved_total / max(1, total), 2),
        "avg_search_ms": round(total_ms / max(1, len(to_search)), 1),
        "out_solutions": args.out_solutions,
    }
    print(json.dumps(summary, indent=2))
    return summary


def main() -> None:
    p = argparse.ArgumentParser(description="Neuro-Symbolic Search over Rust StepEnv")
    p.add_argument("--suite", required=True, help="Path to benchmark .jsonl file")
    p.add_argument(
        "--policy",
        choices=["heuristic", "vllm", "direct"],
        default="heuristic",
    )
    p.add_argument("--vllm-url", default="http://127.0.0.1:8000/v1")
    p.add_argument("--model", default="Qwen3.5-2B")
    p.add_argument("--base-solutions", default="", help="Optional verified base .jsonl.gz")
    p.add_argument("--out-solutions", default="", help="Output .jsonl.gz path")
    p.add_argument("--max-depth", type=int, default=2)
    p.add_argument("--num-candidates", type=int, default=8)
    p.add_argument("--repair-rounds", type=int, default=1)
    p.add_argument("--temperature", type=float, default=0.7)
    p.add_argument("--max-tokens", type=int, default=192)
    p.add_argument("--no-counterexample", action="store_true")
    p.add_argument("--minimal-leaf", action="store_true")
    p.add_argument("--ce-samples", type=int, default=512)
    p.add_argument("--env-workers", type=int, default=16)
    p.add_argument("--concurrency", type=int, default=16)
    p.add_argument("--step-timeout", type=float, default=25.0)
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--bench-bin", default=DEFAULT_BENCH_BIN)
    args = p.parse_args()
    evaluate_suite(args)


if __name__ == "__main__":
    main()
