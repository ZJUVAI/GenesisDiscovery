"""Deterministic tasks. Workers return records and never write files."""

from __future__ import annotations

import itertools
import math
import time
from collections.abc import Iterator
from typing import Any

import mpmath as mp

from genesis.core.numeric import evaluate
from genesis.core.records import digest
from genesis.core.relation import find_relation, find_relation_lll
from genesis.domains.constants import pcf
from genesis.domains.constants.config import (
    CMF,
    PFQ3,
    Box,
    ExperimentConfig,
    Family,
    QuadLin,
    Relations,
)
from genesis.domains.constants.models import (
    PCF,
    Expression,
    atom,
    candidate_record,
    formula_record,
)


def generate_tasks(config: ExperimentConfig) -> Iterator[dict[str, Any]]:
    """Yield small independent tasks in a stable parameter order."""
    g = config.generator
    if isinstance(g, Relations):
        yield {"kind": "relations", "basis": g.basis}
    elif isinstance(g, PFQ3):
        for direction in g.directions:
            yield {
                "kind": "pfq3",
                "start": [r.model_dump() for r in g.start],
                "direction": direction,
            }
    elif isinstance(g, CMF):
        if g.mode == "constraints" and not g.control:
            for prefix in itertools.product(
                range(-g.coeff_range, g.coeff_range + 1), repeat=g.prefix_length
            ):
                yield {"kind": "cmf", **g.model_dump(exclude={"kind"}), "prefix": list(prefix)}
        else:
            yield {"kind": "cmf", **g.model_dump(exclude={"kind"})}
    elif isinstance(g, Box):
        for a in itertools.product(range(-g.range_a, g.range_a + 1), repeat=g.deg_a + 1):
            if a[-1] == 0:
                continue
            for b in itertools.product(range(-g.range_b, g.range_b + 1), repeat=g.deg_b + 1):
                if b[-1]:
                    yield {"kind": "pcf", "a": list(a), "b": list(b)}
    elif isinstance(g, Family):
        for c in range(1, g.cmax + 1):
            if g.kind == "fast":
                root_options: list[list[int] | None] = list(g.roots) if g.roots else [None]
                for roots in root_options:
                    yield {"kind": "fast", "c": c, "roots": roots}
                continue
            numerator = [0] * (2 * g.k) + [-c]
            for lead in range(1, g.amax + 1):
                if g.kind == "apery":
                    for beta in range(-g.low_range, g.low_range + 1):
                        yield {
                            "kind": "pcf",
                            "a": numerator,
                            "b": [beta, lead + 2 * beta, 3 * lead, 2 * lead],
                        }
                else:
                    for low in itertools.product(range(-g.low_range, g.low_range + 1), repeat=g.k):
                        yield {"kind": "pcf", "a": numerator, "b": [*low, lead]}
    elif isinstance(g, QuadLin):
        for al in range(-g.numerator_range, g.numerator_range + 1):
            if al:
                yield {"kind": "quadlin", "al": al}


def task_key(parameters: dict[str, Any]) -> str:
    return digest({"generator_version": 1, "parameters": parameters})


def _pcf_candidates(
    hit: dict[str, Any], config: ExperimentConfig, diagnostic: dict[str, Any] | None = None
) -> list[dict[str, Any]]:
    details = diagnostic if diagnostic is not None else {}
    a, b = tuple(hit["a"]), tuple(hit["b"])
    if len(a) - 1 == 2 * (len(b) - 1):
        disc = b[-1] * b[-1] + 4 * a[-1]
        if disc <= 0:
            details["stage"] = "root_discriminant"
            return []
        root = math.sqrt(disc)
        large = (abs(b[-1]) + root) / 2
        small = abs(abs(b[-1]) - root) / 2
        if small and large / small < float(config.min_rate):
            details["stage"] = "minimum_rate"
            return []
    if pcf.has_zero_term(a, 400):
        details["stage"] = "terminating_numerator"
        return []
    cs = pcf.convergents(a, b, (200, 400))
    if 0 in (cs[200][1], cs[400][1]):
        details["stage"] = "zero_denominator"
        return []
    digits = pcf.agreement(cs[200], cs[400])
    if not math.isfinite(digits) or digits < 30:
        details["stage"] = "depth_agreement"
        return []
    details["search_agreement_digits"] = str(digits)
    dps = min(config.search_dps, int(digits) - 10)
    if dps < 20:
        details["stage"] = "search_precision"
        return []
    finder = find_relation if config.method == "pslq" else find_relation_lll
    result: list[dict[str, Any]] = []
    xformula = formula_record(PCF(a=list(map(str, a)), b=list(map(str, b))))
    with mp.workdps(dps + 20):
        x = mp.mpf(cs[400][0]) / cs[400][1]
        if find_relation([x, mp.mpf(1)], dps, 10**6) is not None:
            details["stage"] = "rational_limit_filter"
            return []
        details["stage"] = "relation_search"
        for target in [hit["target"]] if "target" in hit else config.targets:
            cformula = formula_record(Expression(text=target))
            c = evaluate(target, dps + 20)
            coefficients = finder([x * c, x, c, mp.mpf(1)], dps, config.maxcoeff)
            if coefficients is None or (coefficients[0] == 0 and coefficients[2] == 0):
                continue
            basis: list[dict[str, Any]] = [
                {"op": "product", "args": [atom(xformula["id"]), atom(cformula["id"])]},
                atom(xformula["id"]),
                atom(cformula["id"]),
                {"op": "integer", "value": "1"},
            ]
            candidate = candidate_record(basis, list(map(str, coefficients)))
            result.append(
                {
                    "formulas": [xformula, cformula],
                    "candidate": candidate,
                    "input": {**hit, "search_dps": dps},
                }
            )
    details["candidate_count"] = len(result)
    return result


def execute_task(parameters: dict[str, Any], config: ExperimentConfig) -> dict[str, Any]:
    """Find fixed coefficients. This step grants no evidence level."""
    started = time.process_time()
    candidates: list[dict[str, Any]] = []
    if parameters["kind"] == "relations":
        formulas = [formula_record(Expression(text=t)) for t in parameters["basis"]]
        finder = find_relation if config.method == "pslq" else find_relation_lll
        values = [evaluate(t, config.search_dps + 20) for t in parameters["basis"]]
        coefficients = finder(values, config.search_dps, config.maxcoeff)
        if coefficients is not None:
            candidates.append(
                {
                    "formulas": formulas,
                    "candidate": candidate_record(
                        [atom(f["id"]) for f in formulas], list(map(str, coefficients))
                    ),
                    "input": parameters,
                }
            )
    elif parameters["kind"] == "pcf":
        candidates = _pcf_candidates(parameters, config)
    elif parameters["kind"] == "cmf":
        from genesis.domains.constants.cmf_tasks import search

        return search(parameters, config)
    elif parameters["kind"] == "pfq3":
        from genesis.domains.constants.pfq_tasks import search

        return search(parameters, config)
    else:
        from genesis.domains.constants import fast_family

        g = config.generator
        if not isinstance(g, Family | QuadLin):
            raise ValueError("invalid fast task")
        fast_family.init(config.targets, g.bound)
        if isinstance(g, Family):
            roots = tuple(parameters["roots"]) if parameters["roots"] is not None else None
            hits = fast_family.scan(
                (parameters["c"], g.k, g.amax, g.low_range, g.bound, config.targets, roots)
            )
        else:
            hits = fast_family.scan_quad_lin(
                (parameters["al"], g.lead_max, g.low_range, config.targets)
            )
        for hit in hits:
            candidates.extend(_pcf_candidates(hit, config))
    unique = {c["candidate"]["id"]: c for c in candidates}
    return {"candidates": list(unique.values()), "cpu_seconds": str(time.process_time() - started)}
