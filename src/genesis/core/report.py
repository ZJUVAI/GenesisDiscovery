"""Read-only summaries from formal records."""

from __future__ import annotations

import json
from collections import Counter
from typing import Any

from genesis.core.store import Store


def check_label(status: str, reason: str | None = None) -> str:
    """Describe the check outcome without making a claim about its truth."""
    if status == "passed":
        return "数值复核通过"
    if status == "failed":
        return "残差未达到要求"
    return {
        "residual_rounded_to_zero": "残差为零，位数未测得",  # noqa: RUF001
        "depth_limit": "未在深度上限内收敛",
        "non_finite_value": "求值未得到有限数值",
        "non_finite_residual": "残差未得到有限数值",
        "zero_scale": "相对残差的分母为零",
        "terminating_numerator": "连分数存在零分子，未完成检查",  # noqa: RUF001
        "not_evaluated": "尚未计算",
    }.get(reason or "", "检查未完成")


def query_run(store: Store, run_id: str) -> dict[str, Any]:
    """Return run state, original statements, checks and current evidence."""
    run = store.get("run", id=run_id)
    origins = store.records("origin", run_id=run_id)
    checks = store.records("numeric_check", run_id=run_id)
    ids = {row["candidate_id"] for row in [*origins, *checks]}
    rows = []
    for candidate_id in sorted(ids):
        candidate = store.get("candidate", id=candidate_id)
        relations = store.records("relation", candidate_id=candidate_id)
        history = []
        for check in store.records("numeric_check", candidate_id=candidate_id):
            measurements = [
                {**m, "status_label": check_label(m["status"], m["reason_code"])}
                for m in store.records("numeric_measurement", check_id=check["id"])
            ]
            labels = list(
                dict.fromkeys(
                    m["status_label"] for m in measurements if m["status"] == "inconclusive"
                )
            )
            history.append(
                {
                    **check,
                    "status_label": "; ".join(labels)
                    if check["status"] == "inconclusive" and labels
                    else check_label(check["status"]),
                    "measurements": measurements,
                }
            )
        rows.append(
            {
                "candidate": candidate,
                "formulas": [
                    store.get("formula", id=r["formula_id"])
                    for r in store.records("candidate_formula", candidate_id=candidate_id)
                ],
                "relation": relations[0] if relations else None,
                "checks": history,
                "strong_numeric": bool(history and history[-1]["status"] == "passed"),
                "digits": history[-1]["measurements"][-1]["residual_digits"]
                if history and history[-1]["status"] == "passed"
                else None,
                "evidence": store.records("evidence", candidate_id=candidate_id),
                "origins": store.records("origin", candidate_id=candidate_id),
            }
        )
    return {
        "run": run,
        "summary": {
            "candidates": len(ids),
            "checks": dict(Counter(c["status"] for c in checks)),
            "tasks": dict(Counter(t["status"] for t in store.records("task", run_id=run_id))),
        },
        "results": rows,
        "limitations": [
            "Numeric evidence is not a proof.",
            "No literature review was run.",
            "Known-formula index hits require an exact certificate.",
        ],
    }


def markdown(report: dict[str, Any]) -> str:
    """Render evidence and failed checks without merging levels."""
    run = report["run"]
    lines = [
        f"# {run['config_json'].get('name', run['id'])}",
        "",
        f"Run: {run['id']}",
        f"State: {run['status']}",
        f"Elapsed seconds: {run['elapsed_seconds']}",
        f"CPU seconds: {run['cpu_seconds']}",
        "",
        f"Candidates: {report['summary']['candidates']}",
        "",
    ]
    for item in report["results"]:
        relation = item["relation"]
        lines += [
            f"## {item['candidate']['id']}",
            "",
            f"Level: {relation['level'] if relation else 'no evidence level'}",
            "",
        ]
        lines += ["Statement: " + json.dumps(item["candidate"]["statement_json"]), ""]
        for formula in item["formulas"]:
            lines += [formula["id"] + ": " + json.dumps(formula["definition_json"]), ""]
        lines += ["<details>", "<summary>数值位数与检查历史</summary>", ""]
        for check in item["checks"]:
            lines.append(f"Check {check['id']}: {check['status_label']}")
            for m in check["measurements"]:
                lines.append(
                    f"- Requested {m['requested_dps']}; measured {m['residual_digits']}; "
                    f"{m['status_label']}; reason: {m['reason_code']}"
                )
            lines.append("")
        lines += ["</details>", ""]
    lines.extend(report["limitations"])
    return "\n".join(lines) + "\n"
