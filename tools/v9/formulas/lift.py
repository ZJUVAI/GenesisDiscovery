"""Check the bounded domain and prune proportional changes before discovery."""

from fractions import Fraction as F
from math import gcd, prod, factorial
from pathlib import Path
import gzip, json
from replay_wick import check, require

HERE = Path(__file__).resolve().parent


def domain():
    for j in range(2, 26):
        for m in range(1, 7):
            for d in range(1, 16):
                if (j - 1) * d % m == 0 and (j - 1) * d <= 72 * m:
                    yield j, m, d


def normalize(key):
    j, m, d = key
    g = gcd(m, d)
    return (j, m // g, d // g), g


def scaled(row, g):
    return dict(
        poly=[str(F(v) / (g * g)) for v in row["poly"]],
        coefficient=str(F(row["coefficient"]) / g),
    )


def key_of(t):
    return "law:" + ":".join(map(str, t))


def insert(con, search, digest, compact):
    path = HERE / "laws.json.gz"
    raw = list(domain())
    unique = sorted({normalize(k)[0] for k in raw})
    require(len(raw) == 973 and len(unique) == 429, "domain")
    rows = (
        check("../odd_square", unique, "--general")
        if search
        else json.loads(gzip.decompress(path.read_bytes()))
    )
    bank = dict(zip(unique, rows, strict=True))
    good = []
    bad = []
    for i, k in enumerate(raw):
        base, g = normalize(k)
        w = scaled(bank[base], g)
        good.append((k, w))
        j, m, d = k
        b = (j - 1) * d // m
        # Compare the coefficient with the product obtained by integration by parts.
        expect = -F(
            (j - 1) * factorial(b - 1) * m ** (b - 1), prod(d + i * m for i in range(b))
        )
        require(F(w["coefficient"]) == expect, "coefficient")
        v = w["poly"].copy()
        p = i % len(v)
        v[p] = str(F(v[p]) + 1)
        bad.extend([(k, dict(w, coefficient="0")), (k, dict(w, poly=v))])
    bad.extend(
        [(t, rows[0]) for t in [[1, 1, 1], [3, 0, 1], [3, 2, 0], [2, 3, 1], [25, 1, 4]]]
    )
    require(
        check("series_lift", good + bad) == [True] * len(good) + [False] * len(bad),
        "polynomial replay",
    )
    if search:
        if path.exists():
            require(
                json.loads(gzip.decompress(path.read_bytes())) == rows, "law archive"
            )
        else:
            path.write_bytes(gzip.compress(compact(rows).encode(), mtime=0))
    for k, w in good:
        base, g = normalize(k)
        j, m, d = k
        key = key_of(k)
        a = 1 + (d - 1) % m
        statement = dict(
            j=j, m=m, d=d, power=2, residue=a, branch="0 < r, j*r^m < 1", **w
        )
        con.execute(
            "INSERT INTO formula(id,target,level,kind,statement,origin) VALUES(?,?,'checked',?,?,?)",
            (
                key,
                f"integral:{base[1]}:{a // g}",
                "symbolic" if g == 1 else "scaled",
                compact(statement),
                f"laws.json.gz:{unique.index(base) + 1}",
            ),
        )
        con.execute(
            "INSERT INTO proof VALUES(?,?,?)",
            (key, "derivative_identity", digest([k, w])),
        )
        if g != 1:
            con.execute(
                "INSERT INTO link VALUES(?,?,'scaled_sum',?)",
                (key, key_of(base), str(F(1, g * g))),
            )
    # Compare the primitive itself before attaching the earlier verified endpoints.
    squares = json.loads(gzip.decompress((HERE / "squares.json.gz").read_bytes()))
    for key, statement, origin in con.execute(
        "SELECT id,statement,origin FROM formula WHERE kind='square'"
    ).fetchall():
        s = json.loads(statement)
        params = (2 * s["h"] + 1, 2, s["shift"])
        w = squares[int(origin.split(":")[-1]) - 1]
        require(
            w["poly"] == bank[params]["poly"]
            and w["atanh"] == bank[params]["coefficient"],
            "specialization",
        )
        con.execute(
            "INSERT INTO link VALUES(?,?,'specializes',NULL)", (key, key_of(params))
        )
    print(
        len(raw),
        "symbolic checks",
        len(bank),
        "canonical",
        len(raw) - len(bank),
        "scaled",
        len(bad),
        "rejected",
    )
