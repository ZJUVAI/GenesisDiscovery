"""Verify the saved sign and binary classifications without any search binary."""

from itertools import combinations, product
from pathlib import Path
import gzip
import json
import os
import subprocess

HERE = Path(__file__).resolve().parent
BIN = (
    Path(os.environ.get("CARGO_TARGET_DIR", HERE.parents[1] / "target"))
    / "release/examples"
)
D1 = [3, 12, 15, 48, 51, 60, 63]
D2 = [6, 9, 10, 48, 51, 60, 63]
TEN = [6, 10, 17, 23, 24, 33, 36, 43, 60, 63]
NINE = [10, 12, 18, 23, 29, 36, 39, 43, 48]
ONE = [[1, [1]], [1, [1]]]


def require(ok, stage):
    if not ok:
        raise ValueError(stage)


def check(name, rows, *options):
    data = "".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows)
    result = subprocess.check_output([BIN / name, *options], input=data.encode())
    answers = list(map(json.loads, result.splitlines()))
    require(len(answers) == len(rows), name)
    return answers


def wick_extensions(mask, quads):
    x = [1] * 64
    for i, q in enumerate(quads):
        x[sum(1 << j for j in q)] = 2 * ((mask >> i) & 1) - 1
    choices = {-1, 0, 1}
    for a, b in combinations([i for i in range(64) if i.bit_count() % 2], 2):
        bits = [1 << i for i in range(6) if (a ^ b) >> i & 1]
        if len(bits) <= 2:
            continue
        for s in choices.copy():
            x[63] = s
            terms = {(-1) ** i * x[a ^ bit] * x[b ^ bit] for i, bit in enumerate(bits)}
            if len(terms - {0}) == 1:
                choices.remove(s)
        if not choices:
            break
    return choices


def sign_audit(pack):
    require(
        check("circulation", [pack["all"]], "--cover") == [[3**15, 404217, 256]],
        "five-index coverage",
    )
    five = pack["five"]
    require(
        [tuple(x) for x, w in five] == list(product([-1, 0, 1], repeat=5)),
        "five-index ordering",
    )
    replay = check("five", five, "--patterns")
    require(None not in replay and replay.count(0) == 83, "five-index signed witnesses")
    good = {tuple(p) for (p, w), n in zip(five, replay, strict=True) if not n}
    quads = list(combinations(range(6), 4))
    groups = [
        [quads.index(tuple(j for j in indices if j != i)) for i in indices]
        for indices in combinations(range(6), 5)
    ]
    expected = {
        m
        for m in range(32768)
        if all(tuple(2 * ((m >> j) & 1) - 1 for j in g) in good for g in groups)
    }
    six = pack["six"]
    require(
        len(expected) == len(six) == 4196 and {m for m, w in six} == expected,
        "six-index coverage",
    )
    replay = check("six", six)
    require(
        None not in replay and replay.count(0) == 4147 and sum(replay) == 2469,
        "six-index witnesses",
    )
    require(
        dict(zip((m for m, w in six), replay, strict=True))[1296] == 61,
        "explicit failure",
    )
    missed = {
        m: wick_extensions(m, quads) for (m, _), n in zip(six, replay, strict=True) if n
    }
    require(
        {m: v for m, v in missed.items() if v}
        == {m: {1} for m in [1296, 2144, 2312, 2562, 4176, 8260, 8322, 8449, 16402]},
        "Wick exceptions",
    )
    print(
        "Verified 404217 five-index sign assignments and 4147 strict six-index metrics."
    )


def binary_audit(record, first, replacements):
    groups = json.loads(subprocess.check_output([BIN / "wick_orbits", "--all"]))
    sizes = {tuple(v): n for g in groups for v, n in g}
    require(len(sizes) == 233 and sum(sizes.values()) == 750068, "binary orbit count")
    perm = [0, 2, 3, 1, 4, 5]

    def apply(v, t):
        return sorted(
            t ^ sum(1 << j for i, j in enumerate(perm) if x >> i & 1) for x in v
        )

    failed = {}
    for v, n in sizes.items():
        if len(v) == 7 and apply(v, 46) == D1:
            failed[v] = n
        if len(v) == 7 and apply(v, 43) == D2:
            failed[v] = n
        if len(v) == 10 and sorted(x ^ 12 for x in v) == TEN:
            failed[v] = n
    require(sorted(failed.values()) == [192, 480, 1440], "exception orbits")
    constant = tuple(i for i in range(64) if i.bit_count() % 2 == 0)
    require(sizes.get(constant) == 1 and sizes.get(()) == 1, "constant weights")
    lifts = record["lifts"]
    require(
        len(lifts) == 229
        and {tuple(v) for v, w in lifts} == set(sizes) - set(failed) - {constant},
        "all lifts",
    )
    require(check("wick_arc", lifts) == [256] * 229, "coefficient identities")
    require(
        first[0] == D1 and record["quadratic"][0] == record["mod_two"][0] == TEN,
        "exception labels",
    )
    require(
        check("wick_gap", [[D2, 8, 7, 1]]) == [[[0, 0, 36, 30, 8, 2, 0], 8, 5, 58]],
        "D2",
    )
    require(
        check("wick_lift", [first, record["quadratic"]])
        == [[21, 26, [0, 23, 45, 58]], [4, 11, [29, 34]]],
        "integral exclusions",
    )
    # Bind the two exceptional sums to their stated integer coefficients.
    require(
        all(c in [ONE, [[-1, [1]], [1, [1]]]] for _, _, _, c in first[1]),
        "D1 coefficients",
    )
    require(
        record["quadratic"][1]
        == [[32, 31, [], [[-1, [1]], [1, [1]]]], [35, 28, [], ONE], [49, 14, [], ONE]],
        "ten coefficients",
    )
    require(check("wick_arc", [record["mod_two"]], "--mod-two") == [256], "ten lift")
    nine = [sorted(i ^ 6 for i in NINE), [[i, 63 ^ i, [], ONE] for i in (1, 2, 4)]]
    require(sizes.get(tuple(NINE)) == 1920, "nine orbit")
    require(
        check("wick_lift", [first, nine], "--mod-two")
        == [[21, 26, [0, 23, 45, 58]], [4, 10, [0, 63]]],
        "modular exclusions",
    )
    primes = check("wick_field", [{"Primes": x} for x in lifts])
    require(None not in primes, "constant supports")
    needed = {
        (tuple(v), p) for (v, w), ps in zip(lifts, primes, strict=True) for p in ps
    }
    actual = {(tuple(v), p) for r in replacements for v, p, _ in [r["Replace"]]}
    require(
        (tuple(NINE), 2) in needed
        and actual == needed - {(tuple(NINE), 2)}
        and len(actual) == len(replacements) == 615,
        "prime coverage",
    )
    require(
        check("wick_field", replacements) == [[]] * len(actual), "replacement supports"
    )
    for name in ("wick_span", "wick_degree", "pfaffian_sum"):
        subprocess.run([BIN / name], check=True)
    total = sum(sizes.values())
    print(
        "Verified binary classifications.",
        total,
        total - sum(failed.values()),
        total - 480 - 1440 - sizes[tuple(NINE)],
    )


def main():
    def read(name):
        return json.loads((HERE / name).read_bytes())

    sign_audit(json.loads(gzip.decompress((HERE / "wick_signs.json.gz").read_bytes())))
    binary_audit(
        read("wick_binary.json"), read("wick_lift.json"), read("wick_field.json")
    )


if __name__ == "__main__":
    main()
