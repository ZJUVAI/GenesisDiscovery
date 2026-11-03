"""Fast search: vectorized float continued fractions + meet-in-the-middle table lookup.

For ``a(n) = s * c * n^(2k)`` (s = +-1) and integer ``b`` of degree ``k``:
1. Evaluate x for a whole grid of ``b`` at once with numpy (float64, backward recurrence).
2. Keep x that agree at two depths (fast convergence).
3. Look x up in a table of Moebius images (alpha*t+beta)/(gamma*t+delta) of each target t.
4. Survivors are confirmed with exact integers and PSLQ by the caller.
Float64 is only used to find candidates; nothing is accepted from it.
"""

from __future__ import annotations

import itertools
from typing import Any

import numpy as np

from genesis.core.numeric import evaluate


def moebius_table(targets: list[str], bound: int) -> tuple[np.ndarray, np.ndarray]:
    """Sorted values of (al*t+be)/(ga*t+de) with |coeffs| <= bound; and an index array."""
    rng = np.arange(-bound, bound + 1, dtype=np.float64)
    al, be, ga, de = np.meshgrid(rng, rng, rng, rng, indexing="ij")
    al, be, ga, de = (m.ravel() for m in (al, be, ga, de))
    ok = (al * de - be * ga) != 0
    # drop scalar multiples: keep gcd-reduced tuples with first nonzero coeff positive
    g = np.gcd.reduce(np.stack([al, be, ga, de]).astype(np.int64), axis=0)
    first = np.where(al != 0, al, np.where(be != 0, be, np.where(ga != 0, ga, de)))
    ok &= (g == 1) & (first > 0)
    al, be, ga, de = al[ok], be[ok], ga[ok], de[ok]
    vals, ids = [], []
    for ti, t in enumerate(targets):
        tv = float(evaluate(t, 30))
        den = ga * tv + de
        good = np.abs(den) > 1e-9
        v = (al[good] * tv + be[good]) / den[good]
        vals.append(v)
        ids.append(np.full(v.shape, ti, dtype=np.int32))
    v_all, i_all = np.concatenate(vals), np.concatenate(ids)
    order = np.argsort(v_all)
    return v_all[order], i_all[order]


def x_values(
    a_coeff: float,
    k: int,
    lead: int,
    lows: np.ndarray,
    depth: int,
    roots: tuple[int, ...] | None = None,
) -> np.ndarray:
    """x = a(1)/(b(1)+a(2)/(b(2)+...)) at ``depth`` for each row of ``lows`` (m, k) of b."""
    m = lows.shape[0]
    t = np.zeros(m)
    for n in range(depth, 0, -1):
        bn = np.full(m, float(lead) * n**k)
        for j in range(k):
            bn += lows[:, j] * float(n) ** j
        with np.errstate(all="ignore"):
            an = a_coeff
            for u in roots if roots is not None else (0,) * (2 * k):
                an *= n + u
            t = an / (bn + t)
    return t


def scan(
    args: tuple[int, int, int, int, int, list[str], tuple[int, ...] | None],
) -> list[dict[str, Any]]:
    """One ``c`` and both signs. Returns candidate (a, b, target-index) rows."""
    c, k, amax, rng, _bound, targets, roots = args
    table, ids = _TABLE[0], _TABLE[1]
    lows = np.array(list(itertools.product(range(-rng, rng + 1), repeat=k)), dtype=np.float64)
    out: list[dict[str, Any]] = []
    for sign in (-1, 1):
        for lead in range(1, amax + 1):
            x1 = x_values(sign * c, k, lead, lows, 120, roots)
            x2 = x_values(sign * c, k, lead, lows, 240, roots)
            tol = 1e-12 * np.maximum(1.0, np.abs(x2))
            keep = np.isfinite(x2) & (np.abs(x1 - x2) < tol) & (np.abs(x2) > 1e-6)
            idx = np.nonzero(keep)[0]
            if idx.size == 0:
                continue
            xs = x2[idx]
            pos = np.searchsorted(table, xs)
            for off in (-1, 0):
                p = np.clip(pos + off, 0, table.size - 1)
                near = np.abs(table[p] - xs) < 1e-12 * np.maximum(1.0, np.abs(xs))
                for i in np.nonzero(near)[0]:
                    row = idx[i]
                    b = [int(v) for v in lows[row]] + [lead]
                    a = _roots_poly(sign * c, roots if roots is not None else (0,) * (2 * k))
                    out.append({"a": a, "b": b, "target": targets[int(ids[p[i]])]})
    return out


def _roots_poly(c: int, roots: tuple[int, ...]) -> list[int]:
    """Coefficients (low to high) of c * prod(n + u)."""
    p = [c]
    for u in roots:
        q = [0] * (len(p) + 1)
        for i, v in enumerate(p):
            q[i + 1] += v
            q[i] += v * u
        p = q
    return p


_TABLE: list[np.ndarray] = []


def init(targets: list[str], bound: int) -> None:
    import os

    os.environ["OMP_NUM_THREADS"] = "1"
    t, i = moebius_table(targets, bound)
    _TABLE[:] = [t, i]


def scan_quad_lin(args: tuple[int, int, int, list[str]]) -> list[dict[str, Any]]:
    """a(n) = al n^2 + be n + ga (be, ga, b0 in -rng..rng), b(n) = b1 n + b0. Fixed ``al``."""
    al, b1max, rng, targets = args
    table, ids = _TABLE[0], _TABLE[1]
    r = np.arange(-rng, rng + 1, dtype=np.float64)
    be, ga, b0 = (m.ravel() for m in np.meshgrid(r, r, r, indexing="ij"))
    out: list[dict[str, Any]] = []
    for b1 in range(1, b1max + 1):
        if b1 * b1 + 4 * al <= 0:
            continue
        xs_by_depth = []
        for depth in (120, 240):
            t = np.zeros(be.size)
            for n in range(depth, 0, -1):
                with np.errstate(all="ignore"):
                    t = (al * n * n + be * n + ga) / (b1 * n + b0 + t)
            xs_by_depth.append(t)
        x1, x2 = xs_by_depth
        with np.errstate(all="ignore"):
            keep = (
                np.isfinite(x2)
                & (np.abs(x1 - x2) < 1e-12 * np.maximum(1.0, np.abs(x2)))
                & (np.abs(x2) > 1e-6)
            )
        idx = np.nonzero(keep)[0]
        if idx.size == 0:
            continue
        xs = x2[idx]
        pos = np.searchsorted(table, xs)
        for off in (-1, 0):
            p = np.clip(pos + off, 0, table.size - 1)
            near = np.abs(table[p] - xs) < 1e-12 * np.maximum(1.0, np.abs(xs))
            for i in np.nonzero(near)[0]:
                row = idx[i]
                out.append(
                    {
                        "a": [int(ga[row]), int(be[row]), int(al)],
                        "b": [int(b0[row]), b1],
                        "target": targets[int(ids[p[i]])],
                    }
                )
    return out
