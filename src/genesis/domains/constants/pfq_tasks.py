"""Tasks for independent PCFs from 3F2 contiguous parameter paths.

These tasks construct recurrence coefficients. They do not certify a value map
from a PCF to a hypergeometric function.
"""

from __future__ import annotations

import re
import time
from collections import Counter
from fractions import Fraction
from typing import Any

from genesis.domains.constants import pcf
from genesis.domains.constants.config import ExperimentConfig

_INTEGER_TEXT = re.compile(r"-?(?:0|[1-9][0-9]*)\Z")


def _fraction(value: Any) -> Fraction:
    """Read only the structured rational form used by experiment configs."""
    if not isinstance(value, dict) or set(value) != {"numerator", "denominator"}:
        raise ValueError("3F2 start values must be structured rational objects")
    numerator, denominator = value["numerator"], value["denominator"]
    if (
        not isinstance(numerator, str)
        or not isinstance(denominator, str)
        or _INTEGER_TEXT.fullmatch(numerator) is None
        or _INTEGER_TEXT.fullmatch(denominator) is None
    ):
        raise ValueError("rational numerator and denominator must be integer text")
    if int(denominator) == 0:
        raise ValueError("rational denominator cannot be zero")
    return Fraction(int(numerator), int(denominator))


def search(parameters: dict[str, Any], config: ExperimentConfig) -> dict[str, Any]:
    """Build and screen shifted PCFs for one exact 3F2 direction task."""
    from genesis.domains.constants.generators import _pcf_candidates
    from genesis.domains.constants.pfq3 import trajectory_polys

    started = time.process_time()
    start_data = parameters["start"]
    direction = parameters["direction"]
    if not isinstance(start_data, list) or len(start_data) != 5:
        raise ValueError("3F2 task requires five structured start values")
    start = [_fraction(value) for value in start_data]
    if (
        not isinstance(direction, list)
        or len(direction) != 5
        or any(type(value) is not int for value in direction)
    ):
        raise ValueError("3F2 task direction must contain five integers")

    candidates: dict[str, Any] = {}
    rows: list[dict[str, Any]] = []
    stages: Counter[str] = Counter()
    trajectory_audit: dict[str, Any] | None = None
    try:
        a, b, trajectory_audit = trajectory_polys(start, direction)
    except ValueError as error:
        return {
            "candidates": [],
            "cpu_seconds": str(time.process_time() - started),
            "audit": {
                "parameters": parameters,
                "outcome": "unsupported_path",
                "reason": str(error),
                "trajectory": None,
                "pcfs": [],
                "screen_stages": {},
                "candidate_count": 0,
                "known_cmf_provenance": {
                    "source_url": "https://github.com/RamanujanMachine/ramanujantools",
                    "commit": "e87622c8637b9a292364deea85cb201a00ca3ffc",
                    "scope": "matrix construction source only",
                },
                "value_map_certified": False,
            },
        }

    seen: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for shift in (0, 1, 2):
        shifted_a = pcf._shift(tuple(a), shift)
        shifted_b = pcf._shift(tuple(b), shift)
        shifted_a, shifted_b = pcf.reduce_contract(shifted_a, shifted_b)
        if pcf.has_zero_term(shifted_a, 400):
            stages["terminating_numerator"] += 1
            rows.append(
                {
                    "shift": shift,
                    "a": list(shifted_a),
                    "b": list(shifted_b),
                    "screen": {"stage": "terminating_numerator"},
                    "candidate_ids": [],
                }
            )
            continue
        key = pcf.normalize(shifted_a, shifted_b)
        if key in seen:
            stages["normal_form_hint_duplicate"] += 1
            rows.append(
                {
                    "shift": shift,
                    "a": list(shifted_a),
                    "b": list(shifted_b),
                    "screen": {"stage": "normal_form_hint_duplicate"},
                    "candidate_ids": [],
                }
            )
            continue
        seen.add(key)
        hit = {
            "kind": "pcf",
            "a": list(shifted_a),
            "b": list(shifted_b),
            "path": "3f2_parameter_direction",
            "shift": shift,
            "direction": list(direction),
            "value_map_certified": False,
        }
        diagnostic: dict[str, Any] = {}
        found = _pcf_candidates(hit, config, diagnostic)
        stage = diagnostic.get("stage", "unknown")
        stages[stage] += 1
        rows.append(
            {
                **hit,
                "screen": diagnostic,
                "candidate_ids": [item["candidate"]["id"] for item in found],
            }
        )
        for item in found:
            candidates[item["candidate"]["id"]] = item

    trajectory_audit = {
        **trajectory_audit,
        "known_cmf_provenance": {
            "source_url": "https://github.com/RamanujanMachine/ramanujantools",
            "commit": "e87622c8637b9a292364deea85cb201a00ca3ffc",
            "scope": "matrix construction source only",
        },
    }
    return {
        "candidates": list(candidates.values()),
        "cpu_seconds": str(time.process_time() - started),
        "audit": {
            "parameters": parameters,
            "outcome": "completed",
            "trajectory": trajectory_audit,
            "pcfs": rows,
            "screen_stages": dict(stages),
            "candidate_count": len(candidates),
            "limitations": [
                "The recurrence coefficients define independent PCFs only.",
                "No value map to a 3F2 function is certified.",
                "Screening hits are candidates and carry no evidence level.",
            ],
        },
    }
