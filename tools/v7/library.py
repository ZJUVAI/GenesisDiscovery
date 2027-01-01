"""Generate an answer bank separately from discovery. See PROOFS.md for derivations."""

import json
from fractions import Fraction as F
from math import factorial

from classes import partition, primitive


def library():
    # Reciprocals of exponential Taylor remainders and incomplete beta integrals.
    for b in range(13):
        if b == 1:
            continue  # Same normalized tail as b=0.
        f = factorial(b)
        yield (
            [
                "e",
                [1, b],
                [1, 0],
                [0, 1, f, -sum(f // factorial(j) for j in range(b + 1))],
            ],
            "exp-moment",
            b <= 3,
        )
    x, y = F(1, 2), F(0)
    for d in range(1, 14):
        if d > 1:
            x, y = x * F(2 * d - 3, d - 1), y * F(2 * d - 3, d - 1) - F(1, d - 1)
        m = list(primitive([0, 1, x, y]))
        yield (
            ["pi", [3, d], [-2, 1, 0], m],
            "sine-moment",
            max(map(abs, m)) <= 20 and d <= 12,
        )
    yield ["pi", [2, 1], [1, 0, 0], [0, 4, 1, 0]], "DLMF 4.25.4", True
    yield ["ln2", [6, 3], [-1, 0, 0], [0, 2, 1, 0]], "DLMF 4.25.4", True
    yield (
        ["zeta3", [34, 51, 27, 5], [-1, 0, 0, 0, 0, 0, 0], [0, 6, 1, 0]],
        "arXiv:1907.00205 table 5",
        True,
    )
    yield (
        ["zeta2", [11, 11, 3], [1, 0, 0, 0, 0], [0, 5, 1, 0]],
        "Apery recurrence, table 5",
        True,
    )
    yield (
        ["zeta3", [2, 3, 3, 1], [-1, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0]],
        "Euler series",
        False,
    )
    yield ["zeta2", [2, 2, 1], [-1, 0, 0, 0, 0], [0, 1, 1, 0]], "Euler series", False
    # V=(2n+1)^2, U=-(2n-1)^2. b0=1 is an independent override.
    # This slow control uses b(n)=8n, a(n)=(2n-1)^4, n>=1.
    yield (
        ["catalan", [8, 0], [16, -32, 24, -8, 1], [0, 1, 1, 0]],
        "Euler series b0=1",
        False,
    )


if __name__ == "__main__":
    rows = list(library())
    assert len(partition([r for r, _, _ in rows])) == len(rows)
    for row, source, eligible in rows:
        print(
            json.dumps(
                dict(
                    row=row,
                    source=source,
                    eligible=eligible,
                    b0=1 if row[0] == "catalan" else row[1][-1],
                    exclusion=None
                    if eligible
                    else (
                        "slow"
                        if source.startswith("Euler")
                        else "direct representation outside bounds"
                    ),
                )
            )
        )
