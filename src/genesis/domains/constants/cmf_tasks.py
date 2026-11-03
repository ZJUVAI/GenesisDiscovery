"""CMF pilot tasks. The parent saves the returned search audit."""

from __future__ import annotations

import time
from collections import Counter
from typing import Any

from genesis.domains.constants import cmf, pcf
from genesis.domains.constants.config import ExperimentConfig


def search(parameters: dict[str, Any], config: ExperimentConfig) -> dict[str, Any]:
    """Search independently defined PCFs from CMF rows and diagonal recurrences.

    A recurrence match does not certify a value map to a CMF path.
    """
    from genesis.domains.constants.cmf_search import (
        PairKey,
        canonical_pair_key,
        diagonal_polys,
        sample_pairs,
    )
    from genesis.domains.constants.generators import _pcf_candidates

    started = time.process_time()
    pairs: list[dict[str, Any]]
    system: dict[str, Any] | None = None
    if parameters["control"]:
        pairs = [
            {
                "f": [[3, 0, 1], [2, 1, 2], [1, 2, 2], [0, 3, 1]],
                "fb": [[3, 0, -1], [2, 1, 2], [1, 2, -2], [0, 3, 1]],
                "sample_index": -1,
            }
        ]
        counts = {"control": 1}
    elif parameters.get("mode") == "constraints":
        from genesis.domains.constants.cmf_constraints import constraint_system, search_block

        found_pairs, counts = search_block(
            parameters["degree"], parameters["coeff_range"], tuple(parameters["prefix"])
        )
        pairs = [dict(pair) for pair in found_pairs]
        system = dict(constraint_system(parameters["degree"]))
    else:
        sampled_pairs, counts = sample_pairs(
            parameters["degree"],
            parameters["coeff_range"],
            parameters["sample_size"],
            parameters["seed"],
        )
        pairs = [dict(pair) for pair in sampled_pairs]
    candidates: dict[str, Any] = {}
    rows: list[dict[str, Any]] = []
    skipped_paths: list[dict[str, Any]] = []
    excluded_fields: list[dict[str, Any]] = []
    field_matches: list[dict[str, Any]] = []
    stages: Counter[str] = Counter()
    seen_fields: set[PairKey] = set()
    seen: set[tuple[tuple[int, ...], tuple[int, ...]]] = set()
    for pair in pairs:
        f = {(i, j): c for i, j, c in pair["f"]}
        fb = {(i, j): c for i, j, c in pair["fb"]}
        if not cmf.is_conjugate(f, fb):
            raise ValueError("CMF sample failed exact replay")
        if (
            parameters.get("mode") == "constraints"
            and parameters.get("exact_degree", True)
            and max(i + j for i, j in (*f, *fb)) != parameters["degree"]
        ):
            excluded_fields.append({"pair": pair, "reason": "lower_degree"})
            continue
        from genesis.domains.constants.cmf_classify import match_cubic_family

        match = match_cubic_family(f, fb)
        if match is not None:
            field_matches.append({"pair": pair, "match": match})
            if (
                not parameters["control"]
                and parameters.get("exclude_listed_fields", True)
                and match["rational_transform_to_paper_member"]
            ):
                excluded_fields.append({"pair": pair, "reason": "listed_cubic_field_identity"})
                continue
        if not parameters["control"] and (
            pair.get("homogeneous") or pair.get("translated_homogeneous")
        ):
            excluded_fields.append({"pair": pair, "reason": "homogeneous_or_bounded_shift"})
            continue
        variants = canonical_pair_key(f, fb)
        if any(variant in seen_fields for variant in variants):
            excluded_fields.append({"pair": pair, "reason": "bounded_shift_or_scale_duplicate"})
            continue
        seen_fields.update(variants)
        _, horizontal, _ = cmf.matrices(f, fb)
        if not parameters["control"] and not any(j for i, j in horizontal):
            excluded_fields.append({"pair": pair, "reason": "horizontal_independent_of_y"})
            continue
        shapes = [("row", m, *cmf.row_polys(f, fb, m)) for m in (0, 1, 2)]
        try:
            da, db = diagonal_polys(f, fb)
        except ValueError as error:
            skipped_paths.append({"pair": pair, "reason": str(error)})
        else:
            shapes.append(("diagonal_recurrence", 0, da, db))
        for path, row, a, b in shapes:
            for shift in (0, 1, 2):
                aa = pcf._shift(tuple(a), shift)
                bb = pcf._shift(tuple(b), shift)
                aa, bb = pcf.reduce_contract(aa, bb)
                if pcf.has_zero_term(aa, 400):
                    stages["terminating_numerator"] += 1
                    continue
                key = pcf.normalize(aa, bb)
                if key in seen:
                    stages["normal_form_hint_duplicate"] += 1
                    continue
                seen.add(key)
                hit = {
                    "kind": "pcf",
                    "a": list(aa),
                    "b": list(bb),
                    "cmf_pair": pair,
                    "path": path,
                    "row": row,
                    "shift": shift,
                    "value_map_certified": False,
                }
                diagnostic: dict[str, Any] = {}
                found = _pcf_candidates(hit, config, diagnostic)
                stages[diagnostic["stage"]] += 1
                rows.append(
                    {
                        **hit,
                        "screen": diagnostic,
                        "candidate_ids": [c["candidate"]["id"] for c in found],
                    }
                )
                for item in found:
                    candidates[item["candidate"]["id"]] = item
    return {
        "candidates": list(candidates.values()),
        "cpu_seconds": str(time.process_time() - started),
        "audit": {
            "parameters": parameters,
            "counts": counts,
            "constraint_system": system,
            "pairs": pairs,
            "pcfs": rows,
            "skipped_paths": skipped_paths,
            "excluded_fields": excluded_fields,
            "field_matches": field_matches,
            "screen_stages": dict(stages),
            "candidate_count": len(candidates),
            "limitations": [
                "Finite nullspace coefficient sample; not a complete field search.",
                "PCF normalization supplies hints, not certified equivalence.",
                "No CMF path value map or literature review is certified.",
                "Unidentified PCFs are retained without an evidence level.",
            ],
        },
    }
